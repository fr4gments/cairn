//! Rust: modules, `use`, standard containers and traits.

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::hash::Hash;
use std::rc::Rc;

use anyhow::Result;
use rusqlite::params;

use super::{Link, Receivers, guess};
use crate::db::parent_dir;
use crate::extract::receiver::join;
use crate::extract::rust_std::{self, Container, WRAPPERS};
use crate::model::Confidence;
use crate::python_modules::is_inside;

/// In a type: the argument of the generic alias that it describes.
const ALIAS_PARAM: &str = "$";
/// Prefix of the type of an import that other modules do not see.
const PRIVATE: char = '-';
/// Declarations followed to find one type.
const MAX_DEPTH: usize = 128;
/// `Deref` followed to find one method.
const MAX_DEREFS: usize = 4;

/// Method declared in a trait of the repository.
struct TraitMethod {
    id: i64,
    /// Name of the trait.
    of: String,
    has_body: bool,
    /// Same method in the `impl` blocks of the trait.
    overrides: Vec<i64>,
    /// Implemented for something else than types of the repository, as far as it is known.
    is_open: bool,
}

/// What is already known, for one resolution.
#[derive(Default)]
pub(super) struct Memory {
    known: RefCell<HashMap<(i64, String), Type>>,
    owners: RefCell<HashMap<(i64, String, bool), At>>,
    open_traits: RefCell<HashMap<String, bool>>,
    /// By name of the method.
    traits: RefCell<HashMap<String, Rc<Vec<TraitMethod>>>>,
    /// Declarations being followed, to stop at the ones that lead to themselves.
    active: RefCell<Vec<(i64, String)>>,
    /// Lowest position in `active` that cut an answer short: this answer only holds for the
    /// question asked there.
    cut: Cell<Option<usize>>,
}

/// What is looked for behind a name.
#[derive(Debug, Clone, Copy, PartialEq)]
enum Look {
    Item,
    /// Something of it follows: of a module and a function of the same name, it is the module.
    Module,
    /// Same, for the path of a `use module::*`. Only what a module names itself is considered:
    /// following the other `use other::*` to understand this one could go on for ever.
    Glob,
}

impl Memory {
    fn is_active(&self, file: i64, name: &str) -> bool {
        let active = self.active.borrow();
        let found = active.iter().position(|(f, n)| *f == file && n == name);
        let found = found.or((active.len() >= MAX_DEPTH).then_some(0));
        if let Some(at) = found {
            self.cut
                .set(Some(self.cut.get().map_or(at, |cut| cut.min(at))));
        }
        found.is_some()
    }

    fn is_followed(&self, name: &str) -> bool {
        self.active
            .borrow()
            .iter()
            .any(|(_, active)| active == name)
    }

    /// Keeps the answer of `find`, unless it depends on the way that led here.
    fn remember<K: Eq + Hash, V: Clone>(
        &self,
        answers: &RefCell<HashMap<K, V>>,
        key: K,
        find: impl FnOnce() -> Result<V>,
    ) -> Result<V> {
        let before = self.cut.take();
        let answer = find()?;
        let depth = self.active.borrow().len();
        let cut = self.cut.get().filter(|cut| *cut < depth);
        if cut.is_none() {
            answers.borrow_mut().insert(key, answer.clone());
        }
        self.cut.set(match (before, cut) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        });
        Ok(answer)
    }
}

#[derive(Debug, Clone, PartialEq)]
pub(super) struct Type {
    /// Containers around the type (see `rust_std`).
    wraps: String,
    at: At,
}

#[derive(Debug, Clone, PartialEq)]
enum At {
    Unknown,
    /// Outside of the repository. What comes out of a `generic` one may be back inside.
    External {
        path: String,
        generic: bool,
    },
    /// Type from outside applied to one of the repository, that it may give access to:
    /// `Lazy<Motion>`.
    Applied {
        to: Box<Type>,
    },
    /// Declaration of a file, or the module that the file is when `path` is empty.
    Decl {
        file: i64,
        path: String,
    },
}

impl From<At> for Type {
    fn from(at: At) -> Self {
        Self {
            wraps: String::new(),
            at,
        }
    }
}

fn unknown() -> Type {
    At::Unknown.into()
}

fn module(file: i64) -> Type {
    At::Decl {
        file,
        path: String::new(),
    }
    .into()
}

/// Generic type from outside, applied to `arg`.
fn external_of(path: String, arg: &Type) -> Type {
    let is_std = path.starts_with("std::");
    let name = path.rsplit("::").next().unwrap_or("");
    let wrap = match rust_std::container(name) {
        // The locks of the other crates give their content without a `Result`.
        Some(Container::Wrapper("^", _)) if !is_std => "!",
        Some(Container::Wrapper(wrap, _)) => wrap,
        Some(Container::Transparent) => return arg.clone(),
        None => {
            let is_outside = matches!(arg.at, At::External { .. }) || !arg.wraps.is_empty();
            return if is_std || is_outside {
                At::External {
                    path,
                    generic: false,
                }
                .into()
            } else {
                At::Applied {
                    to: Box::new(arg.clone()),
                }
                .into()
            };
        }
    };
    Type {
        wraps: format!("{wrap}{}", arg.wraps),
        at: arg.at.clone(),
    }
}

/// Segments of a path. The argument of a generic type, between `<` and `>`, is not split.
fn split_path(path: &str) -> Vec<&str> {
    let mut segments = Vec::new();
    let mut depth = 0;
    let mut start = 0;
    for (i, c) in path.char_indices() {
        match c {
            '<' => depth += 1,
            '>' => depth -= 1,
            ':' if depth == 0 => {
                segments.push(&path[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    segments.push(&path[start..]);
    segments.retain(|s| !s.is_empty());
    segments
}

/// `Reply` and `@Motion` for `Reply<@Motion>`.
fn split_argument(segment: &str) -> (&str, Option<&str>) {
    match segment.split_once('<') {
        Some((name, arg)) => (name, arg.strip_suffix('>')),
        None => (segment, None),
    }
}

/// Modules of the standard library whose functions never return a type of the repository.
fn is_plain_std(path: &str) -> bool {
    path.strip_prefix("std::").is_some_and(|rest| {
        matches!(
            rest.split("::").next(),
            Some(
                "primitive"
                    | "string"
                    | "str"
                    | "char"
                    | "env"
                    | "fs"
                    | "process"
                    | "time"
                    | "io"
                    | "path"
                    | "net"
                    | "num"
                    | "fmt"
                    | "ffi"
                    | "f32"
                    | "f64"
            )
        )
    })
}

impl Receivers<'_> {
    pub(super) fn resolve_rust(
        &self,
        home: i64,
        dst_name: &str,
        receiver: &str,
        by_name_only: Link,
    ) -> Result<Link> {
        // `module::function` and `Type::method` already say more than a bare name.
        let is_path = dst_name.contains("::");
        let fallback = if is_path {
            by_name_only
        } else {
            guess(by_name_only)
        };
        let member = dst_name.rsplit("::").next().unwrap_or(dst_name);
        if receiver == rust_std::CLOSURE {
            return Ok((None, None, Confidence::External));
        }
        let mut ty = self.rust_eval(home, &format!("{receiver}::"))?;
        for _ in 0..MAX_DEREFS {
            match self.rust_deref(&ty, member)? {
                Some(target) => ty = target,
                None => break,
            }
        }
        let (file, path) = match ty.at {
            At::External { generic: true, .. } if ty.wraps.is_empty() => return Ok(fallback),
            At::External { path, .. } if ty.wraps.is_empty() => {
                return self.rust_extension(&path, member, by_name_only);
            }
            _ if !ty.wraps.is_empty() => return self.rust_extension("", member, by_name_only),
            At::Applied { to } => {
                return match to.at {
                    At::Decl { file, path } if !path.is_empty() => {
                        match self.rust_members(file, &path, member)?.first() {
                            Some(id) => Ok((Some(*id), None, Confidence::Ambiguous)),
                            None => self.rust_extension("", member, by_name_only),
                        }
                    }
                    _ => Ok(fallback),
                };
            }
            At::Decl { file, path } => (file, path),
            _ => return Ok(fallback),
        };
        if path.is_empty() {
            let found = self.rust_name(file, member, Look::Item, None)?;
            return Ok(match found.at {
                At::External { .. } => (None, None, Confidence::External),
                At::Decl { file, path } if !path.is_empty() => {
                    link(&self.symbols(file, &path)?).unwrap_or(fallback)
                }
                _ => fallback,
            });
        }
        let path = self.rust_enum_of(file, &path)?;
        if let Some(found) = link(&self.rust_members(file, &path, member)?) {
            return self.rust_dispatch(found, member);
        }
        Ok(self
            .rust_default_method(file, &path, member)?
            .unwrap_or(fallback))
    }

    /// `Motion` for a type that has not the method `member`, but `impl Deref<Target = Motion>`,
    /// or for a trait that extends the trait `Motion`.
    fn rust_deref(&self, ty: &Type, member: &str) -> Result<Option<Type>> {
        let At::Decl { file, path } = &ty.at else {
            return Ok(None);
        };
        if !ty.wraps.is_empty() || path.is_empty() || member.is_empty() {
            return Ok(None);
        }
        let target = match self.rust_member_type(*file, path, &join(path, "Target"))? {
            Some(target) => Some(target),
            None => {
                let name = join(path, "^");
                self.type_of(*file, &name)?
                    .map(|ty| self.rust_declared(*file, &name, &ty, Look::Item, None))
                    .transpose()?
            }
        };
        if target.is_some() && !self.rust_members(*file, path, member)?.is_empty() {
            return Ok(None);
        }
        Ok(target)
    }

    /// Method called on a type from outside: only a trait of the repository can provide it.
    fn rust_extension(&self, path: &str, member: &str, by_name_only: Link) -> Result<Link> {
        let traits = self.rust_traits(member)?;
        if traits.is_empty() {
            return Ok((None, None, Confidence::External));
        }
        let ty = path.rsplit("::").next().unwrap_or("");
        if !ty.is_empty() && !ty.ends_with("()") {
            let mut found = Vec::new();
            for method in traits.iter() {
                for file in self.implementations(&method.of, ty)? {
                    // `impl Draw for Node` may be about another `Node`.
                    if !matches!(self.rust_eval(file, &format!("@{ty}"))?.at, At::Decl { .. }) {
                        let own = self.symbols(file, &join(ty, member))?;
                        found.push(own.first().copied().unwrap_or(method.id));
                    }
                }
            }
            if let Some(found) = link(&found) {
                return Ok(found);
            }
        }
        if traits.iter().any(|t| t.is_open) {
            return Ok(guess(by_name_only));
        }
        Ok((None, None, Confidence::External))
    }

    /// Methods called `member` that a trait declares.
    fn rust_traits(&self, member: &str) -> Result<Rc<Vec<TraitMethod>>> {
        if let Some(found) = self.rust.traits.borrow().get(member) {
            return Ok(found.clone());
        }
        // Among the methods of this name: those of the traits, and those of the `impl` blocks.
        let (methods, blocks): (Vec<_>, Vec<_>) = {
            let mut stmt = self.trait_stmt.borrow_mut();
            stmt.query_map(params![member], |r| {
                Ok((
                    r.get::<_, i64>(0)?,
                    r.get::<_, String>(1)?,
                    r.get::<_, bool>(2)?,
                    r.get(3)?,
                ))
            })?
            .collect::<rusqlite::Result<Vec<(i64, String, bool, bool)>>>()?
            .into_iter()
            .partition(|(.., is_trait)| *is_trait)
        };
        let mut found = Vec::new();
        for (id, of, is_declaration, _) in methods {
            let prefix = format!("impl {of} for ");
            let is_open = self.rust_is_open(&of)?;
            let is_override =
                |(_, block, ..): &&(i64, String, bool, bool)| block.starts_with(&prefix);
            found.push(TraitMethod {
                id,
                of,
                has_body: !is_declaration,
                overrides: blocks.iter().filter(is_override).map(|b| b.0).collect(),
                is_open,
            });
        }
        let found = Rc::new(found);
        self.rust
            .traits
            .borrow_mut()
            .insert(member.to_string(), found.clone());
        Ok(found)
    }

    /// See `TraitMethod::is_open`.
    fn rust_is_open(&self, of: &str) -> Result<bool> {
        if let Some(is_open) = self.rust.open_traits.borrow().get(of) {
            return Ok(*is_open);
        }
        let prefix = format!("impl {of} for ");
        let end = format!("impl {of} for!");
        let start = prefix.chars().count() as i64 + 1;
        let (count, others) = {
            let mut stmt = self.implementors_stmt.borrow_mut();
            stmt.query_row(params![prefix, end, start], |r| {
                Ok((r.get::<_, i64>(0)?, r.get::<_, i64>(1)?))
            })?
        };
        let is_open = count == 0 || others > 0;
        self.rust
            .open_traits
            .borrow_mut()
            .insert(of.to_string(), is_open);
        Ok(is_open)
    }

    /// Files that hold `impl Trait for Type`.
    fn implementations(&self, of: &str, ty: &str) -> Result<Vec<i64>> {
        let mut stmt = self.files_stmt.borrow_mut();
        let files = stmt.query_map(params![format!("impl {of} for {ty}")], |r| r.get(0))?;
        Ok(files.collect::<rusqlite::Result<_>>()?)
    }

    /// Method that a type gets from the default body of a trait it implements.
    fn rust_default_method(&self, file: i64, ty: &str, member: &str) -> Result<Option<Link>> {
        let mut found = Vec::new();
        for method in self.rust_traits(member)?.iter() {
            for other in self.implementations(&method.of, ty)? {
                if self.is_same_type(other, file, ty)? != Some(false) {
                    found.push(method.id);
                    break;
                }
            }
        }
        Ok(link(&found))
    }

    /// A call to the method of a trait goes to one of its implementations: certain when there is
    /// only one.
    fn rust_dispatch(&self, found: Link, member: &str) -> Result<Link> {
        let traits = self.rust_traits(member)?;
        let Some(method) = traits.iter().find(|method| Some(method.id) == found.0) else {
            return Ok(found);
        };
        Ok(match (&method.overrides[..], method.has_body) {
            ([], _) => found,
            ([only], false) => (Some(*only), None, found.2),
            _ => (found.0, None, Confidence::Ambiguous),
        })
    }

    /// Methods of a type, which may be written in other files than the type itself.
    fn rust_members(&self, file: i64, ty: &str, member: &str) -> Result<Vec<i64>> {
        let found: Vec<(i64, i64, i64)> = {
            let mut stmt = self.member_stmt.borrow_mut();
            stmt.query_map(params![join(ty, member)], |r| {
                Ok((r.get(0)?, r.get(1)?, r.get(2)?))
            })?
            .collect::<rusqlite::Result<_>>()?
        };
        let mut certain = Vec::new();
        let mut possible = Vec::new();
        for (id, other, rank) in found {
            if self.language(other) != "rust" {
                continue;
            }
            match self.is_same_type(other, file, ty)? {
                Some(true) => certain.push((rank, id)),
                None => possible.push((rank, id)),
                Some(false) => {}
            }
        }
        let mut kept = if certain.is_empty() {
            possible
        } else {
            certain
        };
        kept.sort_unstable();
        let best = kept.first().map(|k| k.0);
        Ok(kept
            .into_iter()
            .filter(|k| Some(k.0) == best)
            .map(|k| k.1)
            .collect())
    }

    /// Whether the type `ty` of a file has the same name and the same origin in another one.
    fn is_same_type(&self, other: i64, file: i64, ty: &str) -> Result<Option<bool>> {
        if other == file {
            return Ok(Some(true));
        }
        Ok(match self.rust_eval(other, &format!("@{ty}"))?.at {
            At::Unknown => None,
            At::External { .. } | At::Applied { .. } => Some(false),
            At::Decl { file: found, path } => Some(found == file && path == ty),
        })
    }

    /// `Kind` for the variant `Kind::Rock`.
    fn rust_enum_of(&self, file: i64, path: &str) -> Result<String> {
        if let Some((owner, _)) = path.rsplit_once("::")
            && self.type_of(file, &join(owner, "*"))?.is_some()
        {
            return Ok(owner.to_string());
        }
        Ok(path.to_string())
    }

    fn rust_eval(&self, home: i64, expr: &str) -> Result<Type> {
        let key = (home, expr.to_string());
        if let Some(ty) = self.rust.known.borrow().get(&key) {
            return Ok(ty.clone());
        }
        self.rust
            .remember(&self.rust.known, key, || self.rust_follow(home, expr, None))
    }

    /// `arg`: what the generic type at the end of `expr` is applied to. An `expr` that ends with
    /// `::` is followed by something else, and one that ends with `::*` is imported whole.
    fn rust_follow(&self, home: i64, expr: &str, arg: Option<&Type>) -> Result<Type> {
        let (expr, look) = match (expr.strip_suffix("::*"), expr.strip_suffix("::")) {
            (Some(expr), _) => (expr, Look::Glob),
            (_, Some(expr)) => (expr, Look::Module),
            _ => (expr, Look::Item),
        };
        let base = expr.trim_start_matches(WRAPPERS);
        let wraps = &expr[..expr.len() - base.len()];
        let mut ty = unknown();
        if let Some(path) = base.strip_prefix(['@', '%']) {
            let segments = split_path(path);
            let mut rest = &segments[..];
            if base.starts_with('%') {
                let Some((name, others)) = segments.split_first() else {
                    return Ok(unknown());
                };
                ty = self.rust_package(home, name, look)?.into();
                rest = others;
            } else if segments.first() == Some(&ALIAS_PARAM) {
                ty = arg.cloned().unwrap_or_else(unknown);
                rest = &segments[1..];
            } else {
                ty = module(home);
            }
            for (i, segment) in rest.iter().enumerate() {
                let is_last = i + 1 == rest.len();
                let (name, own) = split_argument(segment);
                let own = match own {
                    Some(own) => Some(self.rust_follow(home, own, arg)?),
                    None => arg.filter(|_| is_last).cloned(),
                };
                let look = if look == Look::Item && !is_last {
                    Look::Module
                } else {
                    look
                };
                ty = self.rust_step(ty, name, look, own.as_ref())?;
            }
        }
        ty.wraps.insert_str(0, wraps);
        Ok(ty)
    }

    fn rust_step(&self, ty: Type, segment: &str, look: Look, arg: Option<&Type>) -> Result<Type> {
        if !ty.wraps.is_empty() {
            return Ok(match rust_std::step(&ty.wraps, segment) {
                Some(wraps) => Type { wraps, at: ty.at },
                None => unknown(),
            });
        }
        Ok(match ty.at {
            At::Unknown | At::Applied { .. } | At::External { generic: true, .. } => unknown(),
            At::External { path, .. } => {
                let is_value = segment.ends_with("()") || segment.starts_with('[');
                if let Some(method) = segment.strip_suffix("()")
                    && !self.rust_traits(method)?.is_empty()
                {
                    // It may come from a trait of the repository.
                    return Ok(unknown());
                }
                let generic = is_value && !is_plain_std(&path);
                let path = join(&path, segment);
                match arg {
                    Some(arg) => external_of(path, arg),
                    None => At::External { path, generic }.into(),
                }
            }
            At::Decl { file, path } if path.is_empty() => {
                self.rust_name(file, segment, look, arg)?
            }
            At::Decl { file, path } => self.rust_member(file, &path, segment)?,
        })
    }

    /// Follows the type `ty`, written in a file for its declaration `name`.
    fn rust_declared(
        &self,
        file: i64,
        name: &str,
        ty: &str,
        look: Look,
        arg: Option<&Type>,
    ) -> Result<Type> {
        if let Some(wraps) = ty.strip_suffix('(') {
            // A tuple: its parts are described under the same name.
            return Ok(Type {
                wraps: wraps.to_string(),
                at: At::Decl {
                    file,
                    path: name.to_string(),
                },
            });
        }
        if self.rust.is_active(file, name) {
            return Ok(unknown());
        }
        self.rust.active.borrow_mut().push((file, name.to_string()));
        let ty = ty.trim_start_matches(PRIVATE);
        let found = match (look, arg) {
            (Look::Glob, _) => self.rust_eval(file, &format!("{ty}::*")),
            (_, Some(_)) => self.rust_follow(file, ty, arg),
            _ => self.rust_eval(file, ty),
        };
        self.rust.active.borrow_mut().pop();
        found
    }

    /// What a name means in the module that a file is.
    fn rust_name(&self, file: i64, name: &str, look: Look, arg: Option<&Type>) -> Result<Type> {
        let base = name.strip_suffix("()").unwrap_or(name);
        let more = look != Look::Item;
        let found = match name {
            "self" => return Ok(module(file)),
            "crate" => return Ok(self.rust_root(file).map_or_else(unknown, module)),
            "super" => return Ok(self.rust_parent_module(file).map_or_else(unknown, module)),
            _ if look == Look::Glob => {
                if !self.rust_declares(file, base, more, true)? {
                    return Ok(unknown());
                }
                At::Decl {
                    file,
                    path: String::new(),
                }
            }
            _ => {
                let key = (file, name.to_string(), more);
                let known = self.rust.owners.borrow().get(&key).cloned();
                match known {
                    // An import that is being followed does not declare the name it looks for.
                    Some(owner) if !self.rust.is_followed(base) => owner,
                    _ => self
                        .rust
                        .remember(&self.rust.owners, key, || self.rust_owner(file, base, more))?,
                }
            }
        };
        let (file, path) = match found {
            At::Decl { file, path } => (file, path),
            At::External { path, .. } if name.ends_with("()") => {
                return Ok(At::External {
                    path: path + "()",
                    generic: true,
                }
                .into());
            }
            At::External { path, .. } if arg.is_some() => {
                return Ok(arg.map_or_else(unknown, |arg| external_of(path, arg)));
            }
            other => return Ok(other.into()),
        };
        if !path.is_empty() {
            // From `use Kind::*;`
            return self.rust_member(file, &path, name);
        }
        let Some(function) = name.strip_suffix("()") else {
            let child = self.rust_child_module(file, name);
            // `pub use scan::scan;` in `scan::Report`
            if let Some(child) = child.filter(|_| more) {
                return Ok(module(child));
            }
            if let Some(ty) = self.type_of(file, name)?
                && !self.rust.is_active(file, name)
            {
                return self.rust_declared(file, name, &ty, look, arg);
            }
            if let Some(child) = child
                && !self.is_declared(file, name)?
            {
                return Ok(module(child));
            }
            return Ok(At::Decl {
                file,
                path: name.to_string(),
            }
            .into());
        };
        if let Some(ty) = self.type_of(file, name)? {
            return self.rust_declared(file, name, &ty, Look::Item, None);
        }
        let Some(alias) = self.type_of(file, function)? else {
            // `Meters(3.0)`
            let is_type = self.kinds(file, function)?.iter().any(|k| k != "fn");
            let path = function.to_string();
            return Ok(if is_type {
                At::Decl { file, path }.into()
            } else {
                unknown()
            });
        };
        let target = self.rust_declared(file, function, &alias, Look::Item, None)?;
        Ok(match target.at {
            _ if !target.wraps.is_empty() => unknown(),
            At::Decl { file, path } if !path.is_empty() => {
                let call = format!("{path}()");
                match self.type_of(file, &call)? {
                    Some(ty) => self.rust_declared(file, &call, &ty, Look::Item, None)?,
                    None if self.kinds(file, &path)?.iter().any(|k| k != "fn") => {
                        At::Decl { file, path }.into()
                    }
                    None => unknown(),
                }
            }
            At::External { path, .. } => {
                let generic = !is_plain_std(&path);
                At::External {
                    path: path + "()",
                    generic,
                }
                .into()
            }
            _ => unknown(),
        })
    }

    /// Module, or enum, where a name seen from a file is declared: the file itself, or those that
    /// it reaches by `use module::*`.
    fn rust_owner(&self, file: i64, name: &str, more: bool) -> Result<At> {
        // With the right to see what is private in the module.
        let mut queue = vec![(file, true)];
        let mut any_external = false;
        let mut any_unknown = false;
        let mut next = 0;
        while let Some(&(module, sees_private)) = queue.get(next) {
            next += 1;
            if self.rust_declares(module, name, more, sees_private)? {
                return Ok(At::Decl {
                    file: module,
                    path: String::new(),
                });
            }
            let Some(globs) = self.type_of(module, "*")? else {
                continue;
            };
            for glob in globs.split('|') {
                let is_private = glob.starts_with(PRIVATE);
                if is_private && !sees_private {
                    continue;
                }
                let glob = glob.trim_start_matches(PRIVATE);
                match self.rust_eval(module, &format!("{glob}::*"))?.at {
                    At::External { .. } => any_external = true,
                    At::Unknown | At::Applied { .. } => any_unknown = true,
                    At::Decl { file, path } if path.is_empty() => {
                        if queue.iter().all(|(known, _)| *known != file) {
                            queue.push((file, sees_private && glob.starts_with("@super")));
                        }
                    }
                    At::Decl { file, path } => {
                        if self.is_declared(file, &join(&path, name))? {
                            return Ok(At::Decl { file, path });
                        }
                    }
                }
            }
        }
        // Declared by a macro: only its `impl` blocks are known.
        let block = format!("impl {name}");
        for (module, _) in queue {
            if self.is_declared(module, &block)? {
                return Ok(At::Decl {
                    file: module,
                    path: String::new(),
                });
            }
        }
        if !any_external || any_unknown {
            return Ok(At::Unknown);
        }
        let is_somewhere: bool = self.conn.query_row(
            "SELECT EXISTS(SELECT 1 FROM symbols WHERE qualified_name IN (?1, ?2))",
            params![name, block],
            |r| r.get(0),
        )?;
        Ok(if is_somewhere {
            At::Unknown
        } else {
            At::External {
                path: name.to_string(),
                generic: false,
            }
        })
    }

    fn rust_declares(&self, file: i64, name: &str, more: bool, sees_private: bool) -> Result<bool> {
        if more && self.rust_child_module(file, name).is_some() {
            return Ok(true);
        }
        if let Some(ty) = self.type_of(file, name)? {
            // `use other::Kind;` leading back here is not what declares `Kind`.
            if (sees_private || !ty.starts_with(PRIVATE)) && !self.rust.is_active(file, name) {
                return Ok(true);
            }
        }
        Ok(self.is_declared(file, name)? || self.rust_child_module(file, name).is_some())
    }

    /// What `segment` gives on a value of the type `path`, or in its `impl` blocks.
    fn rust_member(&self, file: i64, path: &str, segment: &str) -> Result<Type> {
        let same = || At::Decl {
            file,
            path: path.to_string(),
        };
        let wanted = match segment {
            // `for x in motion`, `motion[i]`
            "[]" => "next()",
            "[i]" => "index()",
            _ => segment,
        };
        let name = join(path, wanted);
        if let Some(ty) = self.rust_member_type(file, path, &name)? {
            return Ok(match segment {
                "[]" => match ty.wraps.strip_prefix('~') {
                    Some(wraps) => Type {
                        wraps: wraps.to_string(),
                        at: ty.at,
                    },
                    None => unknown(),
                },
                _ => ty,
            });
        }
        let owner = self.rust_enum_of(file, path)?;
        if owner != path {
            return self.rust_member(file, &owner, segment);
        }
        if let Some(method) = segment.strip_suffix("()") {
            let gives_itself = matches!(
                method,
                "clone"
                    | "to_owned"
                    | "as_ref"
                    | "as_mut"
                    | "borrow"
                    | "borrow_mut"
                    | "deref"
                    | "deref_mut"
                    | "by_ref"
                    | "default"
                    | "from"
            );
            let is_variant = method.starts_with(|c: char| c.is_uppercase())
                && self.type_of(file, &join(path, "*"))?.is_some();
            return Ok(if gives_itself || is_variant {
                same().into()
            } else {
                unknown()
            });
        }
        let is_variant = self.type_of(file, &join(path, "*"))?.is_some()
            && segment.starts_with(|c: char| c.is_uppercase());
        if is_variant || self.is_declared(file, &name)? {
            return Ok(At::Decl { file, path: name }.into());
        }
        Ok(unknown())
    }

    /// Type of a member, wherever the `impl` block is. Unknown when several blocks (for example
    /// those of two traits) do not agree.
    fn rust_member_type(&self, file: i64, ty: &str, name: &str) -> Result<Option<Type>> {
        let declared: Vec<(i64, String)> = {
            let mut stmt = self.types_by_name_stmt.borrow_mut();
            stmt.query_map(params![name], |r| Ok((r.get(0)?, r.get(1)?)))?
                .collect::<rusqlite::Result<_>>()?
        };
        let mut found: Option<Type> = None;
        for (from, declared) in declared {
            if self.language(from) != "rust" || self.is_same_type(from, file, ty)? != Some(true) {
                continue;
            }
            let ty = self.rust_declared(from, name, &declared, Look::Item, None)?;
            match &found {
                Some(other) if *other != ty => return Ok(Some(unknown())),
                _ => found = Some(ty),
            }
        }
        Ok(found)
    }

    /// True when a file declares this name, as something else than a module file.
    fn is_declared(&self, file: i64, name: &str) -> Result<bool> {
        Ok(self.kinds(file, name)?.iter().any(|kind| kind != "mod"))
    }

    fn kinds(&self, file: i64, name: &str) -> Result<HashSet<String>> {
        let mut stmt = self.kind_stmt.borrow_mut();
        let kinds = stmt.query_map(params![file, name], |r| r.get(0))?;
        Ok(kinds.collect::<rusqlite::Result<_>>()?)
    }

    fn rust_package(&self, home: i64, name: &str, look: Look) -> Result<At> {
        let root = |file: i64| At::Decl {
            file,
            path: String::new(),
        };
        let packages = self.packages_of("rust")?;
        if let Some(package) = packages.iter().find(|p| p.name == name)
            && let Some(file) = self.crate_file(&package.path)
        {
            return Ok(root(file));
        }
        if matches!(name, "std" | "core" | "alloc" | "proc_macro" | "test") {
            return Ok(At::External {
                path: "std".to_string(),
                generic: false,
            });
        }
        // Before the 2018 edition, paths start from the root of the crate.
        if let Some(crate_root) = self.rust_root(home)
            && let Some(module) = self.rust_child_module(crate_root, name)
        {
            return Ok(root(module));
        }
        // `tests::scene()` after `use super::*;`
        if look != Look::Glob {
            let found = self.rust_name(home, name, Look::Module, None)?;
            if matches!(found.at, At::Decl { .. }) && found.wraps.is_empty() {
                return Ok(found.at);
            }
        }
        let home_path = self.path_of(home);
        if packages.iter().any(|p| is_inside(home_path, &p.dir)) {
            return Ok(At::External {
                path: name.to_string(),
                generic: false,
            });
        }
        // Without its `Cargo.toml`, nothing says which crates are in the repository.
        Ok(At::Unknown)
    }

    fn file(&self, path: &str) -> Option<i64> {
        self.file_by_path.get(path).copied()
    }

    /// Root file of a crate: `lib.rs`, or `main.rs` when there is no library.
    fn crate_file(&self, path: &str) -> Option<i64> {
        self.file(path)
            .or_else(|| self.file(&in_dir(parent_dir(path), "main.rs")))
    }

    fn rust_root(&self, file: i64) -> Option<i64> {
        let path = self.path_of(file);
        let (dir, name) = path.rsplit_once('/').unwrap_or(("", path));
        let folder = dir.rsplit('/').next().unwrap_or("");
        let in_src = dir.split('/').any(|d| d == "src");
        let is_root = matches!(name, "main.rs" | "lib.rs")
            || folder == "bin"
            || !in_src && matches!(folder, "tests" | "examples" | "benches");
        if is_root {
            return Some(file);
        }
        let mut dir = dir;
        loop {
            let found = ["lib.rs", "main.rs"]
                .iter()
                .find_map(|n| self.file(&in_dir(dir, n)));
            if found.is_some() || dir.is_empty() {
                return found;
            }
            dir = parent_dir(dir);
        }
    }

    /// File of `mod name;`.
    fn rust_child_module(&self, file: i64, name: &str) -> Option<i64> {
        let path = self.path_of(file);
        let (dir, file_name) = path.rsplit_once('/').unwrap_or(("", path));
        let folder = dir.rsplit('/').next().unwrap_or("");
        let own = in_dir(dir, file_name.strip_suffix(".rs")?);
        let is_root = matches!(file_name, "lib.rs" | "main.rs" | "mod.rs");
        let is_other_root = matches!(folder, "bin" | "tests" | "examples" | "benches");
        let bases = [
            (!is_root).then_some(own.as_str()),
            (is_root || is_other_root).then_some(dir),
        ];
        bases.into_iter().flatten().find_map(|base| {
            self.file(&in_dir(base, &format!("{name}.rs")))
                .or_else(|| self.file(&in_dir(base, &format!("{name}/mod.rs"))))
                .filter(|found| *found != file)
        })
    }

    fn rust_parent_module(&self, file: i64) -> Option<i64> {
        let path = self.path_of(file);
        let own = path.strip_suffix("/mod.rs").or(path.strip_suffix(".rs"))?;
        let mut dir = parent_dir(own);
        loop {
            let beside = (!dir.is_empty()).then(|| format!("{dir}.rs"));
            let found = self
                .file(&in_dir(dir, "mod.rs"))
                .or_else(|| self.file(&beside?))
                .or_else(|| self.file(&in_dir(dir, "lib.rs")))
                .or_else(|| self.file(&in_dir(dir, "main.rs")))
                .filter(|found| *found != file);
            if found.is_some() || dir.is_empty() || dir.ends_with("src") {
                return found;
            }
            // A folder without a file of its own: `mod tests { mod water; }`.
            dir = parent_dir(dir);
        }
    }
}

fn in_dir(dir: &str, name: &str) -> String {
    if dir.is_empty() {
        name.to_string()
    } else {
        format!("{dir}/{name}")
    }
}

/// Certain when there is only one.
fn link(found: &[i64]) -> Option<Link> {
    match found {
        [] => None,
        [only] => Some((Some(*only), None, Confidence::Exact)),
        [first, ..] => Some((Some(*first), None, Confidence::Ambiguous)),
    }
}
