//! C++: namespaces, inheritance, templates and what the standard containers hold.

use std::cell::{OnceCell, RefCell};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use anyhow::Result;
use rusqlite::params;

use super::trail::Trail;
use super::type_expr::{Root, Step, TypeExpr};
use super::{Link, Receivers, guess};
use crate::db::top_dir;
use crate::extract::cpp_scope::is_source_file;
use crate::extract::receiver::join;
use crate::model::Confidence;

/// `operator->` followed to find one member.
const MAX_ARROWS: usize = 4;
/// Files compared to agree on the type of one name.
const MAX_HOMONYMS: usize = 16;
/// Nested arguments kept in one type.
const MAX_TYPE_SIZE: usize = 48;

/// Types given to one name, with the files that do it.
type Facts = Rc<Vec<(i64, String)>>;

/// What is already known, for one resolution.
#[derive(Default)]
pub(super) struct Memory {
    trail: Trail,
    known: RefCell<HashMap<(i64, String), Type>>,
    scopes: RefCell<HashMap<(i64, String), Rc<str>>>,
    /// By qualified name.
    symbols: RefCell<HashMap<String, Rc<Vec<Symbol>>>>,
    facts: RefCell<HashMap<String, Facts>>,
    /// Names given to something, wherever it is.
    names: RefCell<HashMap<String, bool>>,
    /// Last names of what has a type: fields, variables...
    fact_names: OnceCell<HashSet<String>>,
    /// Class -> classes derived from it.
    derived: OnceCell<HashMap<String, Vec<String>>>,
}

#[derive(Debug, Clone)]
struct Symbol {
    id: i64,
    file: i64,
    kind: String,
    is_declaration: bool,
    signature: String,
}

impl Symbol {
    fn is_class(&self) -> bool {
        matches!(self.kind.as_str(), "class" | "struct")
    }

    /// Even without arguments: `#define fileno _fileno`.
    fn is_macro(&self) -> bool {
        self.kind == "macro" || self.signature.starts_with('#')
    }
}

#[derive(Debug, Clone, PartialEq)]
pub(super) struct Type {
    pointers: usize,
    of: Of,
}

#[derive(Debug, Clone, PartialEq)]
enum Of {
    Unknown,
    Namespace(String),
    /// Type or namespace that is not in the repository.
    Outside {
        path: String,
        args: Rc<Vec<Type>>,
    },
    Class {
        name: String,
        /// Files that declare a class of this name, when it is not known which one it is.
        files: Rc<Vec<i64>>,
        args: Rc<Vec<Type>>,
    },
}

/// What the parameters of the templates stand for.
#[derive(Clone, Copy)]
struct Params<'p> {
    of_class: &'p [Type],
    of_function: &'p [Type],
}

const NO_PARAMS: Params = Params {
    of_class: &[],
    of_function: &[],
};

impl Type {
    const UNKNOWN: Self = Self {
        pointers: 0,
        of: Of::Unknown,
    };

    fn of(of: Of) -> Self {
        Self { pointers: 0, of }
    }

    fn outside(path: &str, args: Vec<Type>) -> Self {
        let ty = Self::of(Of::Outside {
            path: path.to_string(),
            args: Rc::new(args),
        });
        if ty.size() > MAX_TYPE_SIZE {
            return Self::UNKNOWN;
        }
        ty
    }

    fn plain() -> Self {
        Self::outside("std::primitive", Vec::new())
    }

    fn args(&self) -> &[Type] {
        match &self.of {
            Of::Outside { args, .. } | Of::Class { args, .. } => args,
            _ => &[],
        }
    }

    fn size(&self) -> usize {
        1 + self.args().iter().map(Self::size).sum::<usize>()
    }

    fn pointed(mut self, times: usize) -> Self {
        if self.of != Of::Unknown {
            self.pointers += times;
        }
        self
    }

    /// Made only of what is outside of the repository.
    fn is_outside(&self) -> bool {
        matches!(self.of, Of::Outside { .. }) && self.args().iter().all(Self::is_outside)
    }
}

impl Receivers<'_> {
    pub(super) fn resolve_cpp(
        &self,
        file: i64,
        dst_name: &str,
        receiver: &str,
        by_name_only: Link,
    ) -> Result<Link> {
        let member = dst_name.rsplit("::").next().unwrap_or(dst_name);
        let (receiver, is_qualified) = match receiver.strip_suffix("::") {
            Some(owner) => (owner, true),
            None => (receiver, false),
        };
        let expr = TypeExpr::parse(receiver);
        if let Root::Scope(scope) = &expr.root
            && expr.steps.is_empty()
        {
            return self.cpp_function(file, scope, member, by_name_only);
        }
        let ty = self.cpp_eval(file, receiver, NO_PARAMS)?;
        Ok(match &ty.of {
            Of::Outside { .. } => (None, None, Confidence::External),
            Of::Class { name, files, .. }
                if ty.pointers == 0 && self.is_cpp_seen(file, files)? =>
            {
                match self.cpp_method(file, name, files, member, !is_qualified)? {
                    Found::Link(link) => link,
                    Found::Outside => (None, None, Confidence::External),
                    Found::Unknown | Found::Nothing => guess(by_name_only),
                }
            }
            Of::Namespace(name) => match self.cpp_named(file, name, member)? {
                Some(link) => link,
                None if name == "std" => (None, None, Confidence::External),
                None => by_name_only,
            },
            _ if is_qualified => by_name_only,
            _ => guess(by_name_only),
        })
    }

    /// `at()` alone, called from `scope`.
    fn cpp_function(&self, file: i64, scope: &str, name: &str, by_name_only: Link) -> Result<Link> {
        // A class whose members are not all known.
        let mut is_open = false;
        let scope = self.cpp_scope(file, scope)?;
        for level in levels(&scope) {
            if self.is_cpp_class(level)? {
                let files = self.cpp_class_files(file, level)?;
                match self.cpp_method(file, level, &files, name, true)? {
                    Found::Link(link) => return Ok(link),
                    Found::Outside | Found::Unknown => is_open = true,
                    Found::Nothing => {}
                }
            } else if let Some(link) = self.cpp_named(file, level, name)? {
                return Ok(link);
            }
        }
        for used in self.cpp_used_namespaces(file)? {
            if let Some(link) = self.cpp_named(file, &used, name)? {
                return Ok(link);
            }
        }
        if by_name_only.0.is_none() {
            return Ok(by_name_only);
        }
        // The arguments may lead to a function of another namespace, never to a method.
        Ok(if is_open || !self.is_only_method(file, name)? {
            guess(by_name_only)
        } else {
            (None, None, Confidence::External)
        })
    }

    /// True when every declaration of this name is a method, and none is in this file: a macro may
    /// hide that the call is in the same class.
    fn is_only_method(&self, file: i64, name: &str) -> Result<bool> {
        for (from, qualified) in &self.cpp_named_so(name)? {
            let of_class = match qualified.rsplit_once("::") {
                Some((owner, _)) => self.is_cpp_class(&self.cpp_scope(*from, owner)?)?,
                None => false,
            };
            if !of_class || *from == file {
                return Ok(false);
            }
            for level in levels(qualified).skip(2) {
                let facts = self.cpp_facts(&join(level, name))?;
                if facts
                    .iter()
                    .any(|(_, fact)| fact == "?" || fact.starts_with('='))
                {
                    // `friend Motion at(Motion);`
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// `(file, qualified name)` of everything that has this last name.
    fn cpp_named_so(&self, name: &str) -> Result<Vec<(i64, String)>> {
        let mut stmt = self.cpp_named_stmt.borrow_mut();
        let named = stmt.query_map(params![name], |r| Ok((r.get(0)?, r.get(1)?)))?;
        Ok(named.collect::<rusqlite::Result<_>>()?)
    }

    /// Function, class or macro called through a namespace, empty for the global one.
    fn cpp_named(&self, file: i64, namespace: &str, name: &str) -> Result<Option<Link>> {
        let qualified = join(namespace, name);
        let symbols = self.cpp_symbols(&qualified)?;
        // A method cannot be named like a class: it is a class that a macro hides, read as a function.
        let is_class = symbols.iter().any(Symbol::is_class);
        let mut found: Vec<&Symbol> = Vec::new();
        for symbol in symbols.iter() {
            if symbol.kind != "mod"
                && !(is_class && symbol.kind == "method")
                && self.is_cpp_usable(file, &qualified, symbol)?
            {
                found.push(symbol);
            }
        }
        if !found.is_empty() {
            return Ok(Some(self.cpp_link(file, &qualified, &found)?));
        }
        // `using other::at;`
        for (from, fact) in self.cpp_facts(&qualified)?.iter() {
            let Some(target) = fact.strip_prefix('=') else {
                continue;
            };
            let Some((owner, name)) = target.rsplit_once([':', '/', '@']) else {
                continue;
            };
            if self.cpp.trail.is_active(*from, &qualified) {
                continue;
            }
            self.cpp.trail.enter(*from, &qualified);
            let owner = owner.trim_end_matches(':');
            let link = if owner.is_empty() || owner.ends_with('/') {
                self.cpp_named(*from, "", name)
            } else {
                match self.cpp_eval(*from, owner, NO_PARAMS)?.of {
                    Of::Namespace(of) => self.cpp_named(*from, &of, name),
                    // `friend Motion at(Motion);`
                    Of::Class {
                        name: class, files, ..
                    } => match self.cpp_method(*from, &class, &files, name, false)? {
                        Found::Link(link) => Ok(Some(link)),
                        _ => Ok(None),
                    },
                    Of::Outside { .. } => Ok(Some((None, None, Confidence::External))),
                    _ => Ok(None),
                }
            };
            self.cpp.trail.leave();
            if let Some(link) = link? {
                return Ok(Some(link));
            }
        }
        Ok(None)
    }

    /// Whether a file may use what another one declares: not the classes, the macros and the
    /// `static` functions of a `.cpp` file.
    fn is_cpp_usable(&self, file: i64, qualified: &str, symbol: &Symbol) -> Result<bool> {
        Ok(self.is_cpp_visible(file, symbol.file)?
            || !symbol.is_class()
                && !symbol.is_macro()
                && self.type_of(symbol.file, &join(qualified, "!"))?.is_none())
    }

    fn is_cpp_seen(&self, file: i64, declared_in: &[i64]) -> Result<bool> {
        for from in declared_in {
            if self.is_cpp_visible(file, *from)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether what is written in the file `from` can be read from `file`: its own, a header, or
    /// a file that it includes.
    fn is_cpp_visible(&self, file: i64, from: i64) -> Result<bool> {
        if file == from {
            return Ok(true);
        }
        let path = self.path_of(from);
        let name = path.rsplit('/').next().unwrap_or(path);
        if !is_source_file(name) {
            return Ok(true);
        }
        let included = self.type_of(file, "+")?.unwrap_or_default();
        Ok(included.split('|').any(|other| other == name))
    }

    /// Method of a class or of the ones that it extends.
    fn cpp_method(
        &self,
        file: i64,
        class: &str,
        files: &Rc<Vec<i64>>,
        member: &str,
        may_be_virtual: bool,
    ) -> Result<Found> {
        let mut is_unknown = false;
        let mut is_outside = false;
        let mut classes = vec![(class.to_string(), Rc::clone(files))];
        let mut next = 0;
        while let Some((name, files)) = classes.get(next).cloned() {
            next += 1;
            let qualified = join(&name, member);
            let symbols = self.cpp_symbols(&qualified)?;
            let mut found: Vec<&Symbol> = Vec::new();
            for symbol in symbols.iter().filter(|s| s.kind != "mod") {
                // Another class of the same name has its own methods.
                if files.contains(&symbol.file)
                    || !self
                        .cpp_symbols(&name)?
                        .iter()
                        .any(|s| s.is_class() && s.file == symbol.file)
                {
                    found.push(symbol);
                }
            }
            if !found.is_empty() {
                let link = self.cpp_link(file, &qualified, &found)?;
                if may_be_virtual && self.is_cpp_overridden(class, &classes, member)? {
                    return Ok(Found::Link(guess(link)));
                }
                return Ok(Found::Link(link));
            }
            for from in files.iter() {
                if self.type_of(*from, &qualified)?.is_some() {
                    // `button.on_click()`: calls what the field holds.
                    return Ok(Found::Outside);
                }
                for base in self.cpp_bases(*from, &name, NO_PARAMS)? {
                    match base.of {
                        Of::Class { name, files, .. } => {
                            if !classes.iter().any(|(known, _)| *known == name) {
                                classes.push((name, files));
                            }
                        }
                        Of::Outside { .. } => is_outside = true,
                        _ => is_unknown = true,
                    }
                }
            }
        }
        Ok(match (is_unknown, is_outside) {
            (true, _) => Found::Unknown,
            (_, true) => Found::Outside,
            _ => Found::Nothing,
        })
    }

    /// True when a virtual method of `class`, found in the last of `searched`, is defined again
    /// by a class derived from it.
    fn is_cpp_overridden(
        &self,
        class: &str,
        searched: &[(String, Rc<Vec<i64>>)],
        member: &str,
    ) -> Result<bool> {
        let mut pending = vec![class.to_string()];
        let mut seen: HashSet<String> = HashSet::new();
        let mut is_overridden = false;
        let derived = self.cpp_derived()?;
        while let Some(name) = pending.pop() {
            for other in derived.get(&name).into_iter().flatten() {
                if seen.insert(other.clone()) {
                    is_overridden |= !self.cpp_symbols(&join(other, member))?.is_empty();
                    pending.push(other.clone());
                }
            }
        }
        if !is_overridden {
            return Ok(false);
        }
        // `virtual` may only be written in the first class that declares the method.
        let mut classes: Vec<(String, Rc<Vec<i64>>)> = searched.to_vec();
        let mut next = 0;
        while let Some((name, files)) = classes.get(next).cloned() {
            next += 1;
            let is_virtual = |s: &Symbol| {
                s.signature
                    .split(|c: char| !c.is_alphanumeric() && c != '_')
                    .any(|word| matches!(word, "virtual" | "override" | "final"))
            };
            if self
                .cpp_symbols(&join(&name, member))?
                .iter()
                .any(is_virtual)
            {
                return Ok(true);
            }
            for from in files.iter() {
                for base in self.cpp_bases(*from, &name, NO_PARAMS)? {
                    if let Of::Class { name, files, .. } = base.of
                        && !classes.iter().any(|(known, _)| *known == name)
                    {
                        classes.push((name, files));
                    }
                }
            }
        }
        Ok(false)
    }

    fn cpp_derived(&self) -> Result<&HashMap<String, Vec<String>>> {
        if let Some(derived) = self.cpp.derived.get() {
            return Ok(derived);
        }
        let classes: Vec<(i64, String)> = {
            let mut stmt = self.conn.prepare(
                "SELECT t.file_id, t.name FROM types t JOIN files f ON f.id = t.file_id
                 WHERE t.name LIKE '%::^' AND f.language = 'cpp' ORDER BY f.path, t.name",
            )?;
            stmt.query_map([], |r| Ok((r.get(0)?, r.get(1)?)))?
                .collect::<rusqlite::Result<_>>()?
        };
        let mut derived: HashMap<String, Vec<String>> = HashMap::new();
        for (file, fact) in classes {
            let class = fact.trim_end_matches("::^");
            for base in self.cpp_bases(file, class, NO_PARAMS)? {
                if let Of::Class { name, .. } = base.of {
                    derived.entry(name).or_default().push(class.to_string());
                }
            }
        }
        Ok(self.cpp.derived.get_or_init(|| derived))
    }

    /// Definitions first. In a `.cpp` file that says `using namespace a;`, `Motion::at` may be
    /// the definition of `a::Motion::at`.
    fn cpp_link(&self, file: i64, qualified: &str, found: &[&Symbol]) -> Result<Link> {
        let mut defined: Vec<Symbol> = found
            .iter()
            .filter(|s| !s.is_declaration)
            .map(|s| (*s).clone())
            .collect();
        // Definitions of a method whose class is not certain.
        let mut is_guess = false;
        let owner = qualified.rsplit_once("::").map_or("", |(owner, _)| owner);
        if defined.is_empty() {
            let mut rest = qualified;
            while let Some((_, shorter)) = rest.split_once("::") {
                rest = shorter;
                let Some((short, _)) = rest.rsplit_once("::") else {
                    break;
                };
                if self.is_cpp_class(short)? {
                    continue;
                }
                for symbol in self.cpp_symbols(rest)?.iter().filter(|s| !s.is_declaration) {
                    let full = self.cpp_scope(symbol.file, short)?;
                    if *full == *owner {
                        defined.push(symbol.clone());
                    } else if *full == *short {
                        let name = rest.rsplit("::").next().unwrap_or(rest);
                        let ending = format!("::{rest}");
                        is_guess |= self
                            .cpp_named_so(name)?
                            .iter()
                            .any(|(_, other)| other != qualified && other.ends_with(&ending));
                        defined.push(symbol.clone());
                    }
                }
            }
        }
        if defined.is_empty() {
            defined = found.iter().map(|s| (*s).clone()).collect();
        }
        let own: Vec<&Symbol> = defined.iter().filter(|s| s.file == file).collect();
        let found = if own.is_empty() {
            defined.iter().collect()
        } else {
            own
        };
        Ok(match found[..] {
            [] => (None, None, Confidence::Unresolved),
            [only] if !is_guess => (Some(only.id), None, Confidence::Exact),
            [first, ..] => {
                let near = found
                    .iter()
                    .find(|s| top_dir(self.path_of(s.file)) == top_dir(self.path_of(file)));
                (Some(near.unwrap_or(&first).id), None, Confidence::Ambiguous)
            }
        })
    }

    fn cpp_symbols(&self, qualified: &str) -> Result<Rc<Vec<Symbol>>> {
        if let Some(symbols) = self.cpp.symbols.borrow().get(qualified) {
            return Ok(Rc::clone(symbols));
        }
        let symbols: Vec<Symbol> = {
            let mut stmt = self.cpp_symbol_stmt.borrow_mut();
            stmt.query_map(params![qualified], |r| {
                Ok(Symbol {
                    id: r.get(0)?,
                    file: r.get(1)?,
                    kind: r.get(2)?,
                    is_declaration: r.get(3)?,
                    signature: r.get(4)?,
                })
            })?
            .collect::<rusqlite::Result<_>>()?
        };
        let symbols = Rc::new(symbols);
        self.cpp
            .symbols
            .borrow_mut()
            .insert(qualified.to_string(), Rc::clone(&symbols));
        Ok(symbols)
    }

    /// Types given to a name, in the order of the files.
    fn cpp_facts(&self, name: &str) -> Result<Facts> {
        if let Some(facts) = self.cpp.facts.borrow().get(name) {
            return Ok(Rc::clone(facts));
        }
        let facts: Vec<(i64, String)> = {
            let mut stmt = self.types_by_name_stmt.borrow_mut();
            stmt.query_map(params![name], |r| Ok((r.get(0)?, r.get(1)?)))?
                .collect::<rusqlite::Result<_>>()?
        };
        let facts: Facts = Rc::new(
            facts
                .into_iter()
                .filter(|(file, _)| self.language(*file) == "cpp")
                .collect(),
        );
        self.cpp
            .facts
            .borrow_mut()
            .insert(name.to_string(), Rc::clone(&facts));
        Ok(facts)
    }

    fn is_cpp_class(&self, name: &str) -> Result<bool> {
        Ok(!name.is_empty() && self.cpp_symbols(name)?.iter().any(Symbol::is_class))
    }

    /// The class of this file, or else every one of this name that can be seen from it.
    fn cpp_class_files(&self, file: i64, name: &str) -> Result<Rc<Vec<i64>>> {
        let symbols = self.cpp_symbols(name)?;
        let mut files: Vec<i64> = symbols
            .iter()
            .filter(|s| s.is_class())
            .map(|s| s.file)
            .collect();
        files.dedup();
        if files.contains(&file) {
            return Ok(Rc::new(vec![file]));
        }
        let mut visible = Vec::new();
        for from in &files {
            if self.is_cpp_visible(file, *from)? {
                visible.push(*from);
            }
        }
        // `class Motion::Impl;` in a header is defined by the file that includes it.
        let is_header = !is_source_file(self.path_of(file));
        Ok(Rc::new(if visible.is_empty() && is_header {
            files
        } else {
            visible
        }))
    }

    /// Full name of a scope: `a::Motion` for the `Motion::at` of a file that says
    /// `using namespace a;`, or whose `namespace a` is hidden by a macro.
    fn cpp_scope(&self, file: i64, scope: &str) -> Result<Rc<str>> {
        let key = (file, scope.to_string());
        if let Some(found) = self.cpp.scopes.borrow().get(&key) {
            return Ok(Rc::clone(found));
        }
        let mut full = scope.to_string();
        for level in levels(scope).filter(|level| !level.is_empty()) {
            if self.is_cpp_class(level)? || self.is_cpp_namespace(level)? {
                break;
            }
            if let Some(class) = self.cpp_full_class(file, level)? {
                full = class + &scope[level.len()..];
                break;
            }
        }
        let full: Rc<str> = Rc::from(full);
        // Without the namespaces that the file uses while they are being looked for.
        if !self.cpp.trail.is_active(file, "*") {
            self.cpp.scopes.borrow_mut().insert(key, Rc::clone(&full));
        }
        Ok(full)
    }

    /// The class that a file calls `level` although it is in a namespace.
    fn cpp_full_class(&self, file: i64, level: &str) -> Result<Option<String>> {
        for used in self.cpp_used_namespaces_but(file, level)? {
            let class = join(&used, level);
            if self.is_cpp_class(&class)? {
                return Ok(Some(class));
            }
        }
        let last = level.rsplit("::").next().unwrap_or(level);
        let classes: Vec<String> = {
            let mut stmt = self.cpp_class_stmt.borrow_mut();
            stmt.query_map(params![last], |r| r.get(0))?
                .collect::<rusqlite::Result<_>>()?
        };
        let ending = format!("::{level}");
        let mut classes = classes.into_iter().filter(|class| class.ends_with(&ending));
        Ok(classes.next().filter(|_| classes.next().is_none()))
    }

    /// Whether something of the repository has this name, wherever it is.
    fn is_cpp_name(&self, name: &str) -> Result<bool> {
        if let Some(known) = self.cpp.names.borrow().get(name) {
            return Ok(*known);
        }
        let known = {
            let mut stmt = self.cpp_named_stmt.borrow_mut();
            stmt.exists(params![name])?
        };
        let known = known || self.cpp_fact_names()?.contains(name);
        self.cpp.names.borrow_mut().insert(name.to_string(), known);
        Ok(known)
    }

    fn cpp_fact_names(&self) -> Result<&HashSet<String>> {
        if let Some(names) = self.cpp.fact_names.get() {
            return Ok(names);
        }
        let mut stmt = self.conn.prepare(
            "SELECT t.name FROM types t JOIN files f ON f.id = t.file_id WHERE f.language = 'cpp'",
        )?;
        let mut names = HashSet::new();
        let mut rows = stmt.query([])?;
        while let Some(row) = rows.next()? {
            let name = row.get_ref(0)?.as_str()?;
            let last = name.rsplit("::").next().unwrap_or(name);
            names.insert(last.trim_end_matches("()").to_string());
        }
        Ok(self.cpp.fact_names.get_or_init(|| names))
    }

    /// `using namespace a;` of a file.
    fn cpp_used_namespaces(&self, file: i64) -> Result<Vec<String>> {
        let mut found = Vec::new();
        let used = self.type_of(file, "*")?.unwrap_or_default();
        for path in used.split('|').filter(|path| !path.is_empty()) {
            if let Of::Namespace(name) = self.cpp_eval(file, path, NO_PARAMS)?.of {
                found.push(name);
            }
        }
        Ok(found)
    }

    fn cpp_eval(&self, file: i64, expr: &str, params: Params) -> Result<Type> {
        if !params.of_class.is_empty() || !params.of_function.is_empty() {
            return self.cpp_walk(file, &TypeExpr::parse(expr), params);
        }
        let key = (file, expr.to_string());
        if let Some(ty) = self.cpp.known.borrow().get(&key) {
            return Ok(ty.clone());
        }
        self.cpp.trail.remember(&self.cpp.known, key, || {
            self.cpp_walk(file, &TypeExpr::parse(expr), params)
        })
    }

    fn cpp_walk(&self, file: i64, expr: &TypeExpr, params: Params) -> Result<Type> {
        let mut steps = &expr.steps[..];
        let mut ty = match &expr.root {
            Root::Unknown | Root::Import(_) => Type::UNKNOWN,
            Root::Outside => {
                let path: Vec<&str> = steps.iter().map(|s| s.name.as_str()).collect();
                steps = &[];
                Type::outside(&path.join("::"), Vec::new())
            }
            Root::Param(param) => {
                let (values, index) = match param.strip_prefix('T') {
                    Some(index) => (params.of_class, index),
                    None => (params.of_function, param.trim_start_matches('F')),
                };
                let value = index.parse::<usize>().ok().and_then(|i| values.get(i));
                value.cloned().unwrap_or(Type::UNKNOWN)
            }
            Root::Scope(scope) => match steps.split_first() {
                Some((first, rest)) => {
                    steps = rest;
                    self.cpp_name(file, scope, first, params)?
                }
                None => Type::UNKNOWN,
            },
        };
        for step in steps {
            ty = self.cpp_step(file, ty, step, params)?;
            if ty.of == Of::Unknown {
                break;
            }
        }
        Ok(ty.pointed(expr.pointers))
    }

    fn cpp_args(&self, file: i64, step: &Step, params: Params) -> Result<Vec<Type>> {
        step.args
            .iter()
            .map(|arg| self.cpp_walk(file, arg, params))
            .collect()
    }

    /// What a name leads to, read in `scope`.
    fn cpp_name(&self, file: i64, scope: &str, step: &Step, params: Params) -> Result<Type> {
        let args = self.cpp_args(file, step, params)?;
        let scope = self.cpp_scope(file, scope)?;
        for level in levels(&scope) {
            let found = if self.is_cpp_class(level)? {
                let files = self.cpp_class_files(file, level)?;
                self.cpp_member(level, &files, &[], step, &args)?
            } else {
                self.cpp_entity(file, &join(level, &step.name), step.is_call, &args)?
            };
            if let Some(ty) = found {
                return Ok(ty);
            }
        }
        for used in self.cpp_used_namespaces_but(file, &step.name)? {
            let name = join(&used, &step.name);
            if let Some(ty) = self.cpp_entity(file, &name, step.is_call, &args)? {
                return Ok(ty);
            }
            if used == "std" && is_std_name(&step.name) {
                return Ok(std_name(step, args));
            }
        }
        // What a function of a library returns may depend on its arguments. In a file that could not
        // be read entirely (`!`), the name may be one of those that were missed.
        let is_missed =
            step.is_call || self.is_cpp_name(&step.name)? || self.type_of(file, "!")?.is_some();
        Ok(if is_missed {
            Type::UNKNOWN
        } else {
            Type::outside(&step.name, args)
        })
    }

    /// Namespaces used by a file, unless this name is being looked for to find one of them.
    fn cpp_used_namespaces_but(&self, file: i64, name: &str) -> Result<Vec<String>> {
        if self.cpp.trail.is_active(file, "*") || name == "std" {
            return Ok(Vec::new());
        }
        self.cpp.trail.enter(file, "*");
        let used = self.cpp_used_namespaces(file);
        self.cpp.trail.leave();
        used
    }

    /// What a qualified name is: `None` when nothing has it.
    fn cpp_entity(
        &self,
        file: i64,
        qualified: &str,
        is_call: bool,
        args: &[Type],
    ) -> Result<Option<Type>> {
        if is_call && let Some(ty) = self.cpp_fact(file, &format!("{qualified}()"), &[], args)? {
            return Ok(Some(ty));
        }
        let symbols = self.cpp_symbols(qualified)?;
        let is_kind = |kind: &str| symbols.iter().any(|s| s.kind == kind);
        let facts = self.cpp_facts(qualified)?;
        let is_same = facts.iter().any(|(_, fact)| fact.starts_with('='));
        if is_call && is_same {
            // `using a::make;`
            return Ok(Some(self.cpp_same(file, qualified, &facts, args)?));
        }
        if !facts.is_empty() && (!is_call || is_kind("type")) {
            return self.cpp_fact(file, qualified, args, &[]);
        }
        if symbols.iter().any(Symbol::is_class) {
            let files = self.cpp_class_files(file, qualified)?;
            if files.is_empty() {
                return Ok(Some(Type::UNKNOWN));
            }
            return Ok(Some(Type::of(Of::Class {
                name: qualified.to_string(),
                files,
                args: Rc::new(args.to_vec()),
            })));
        }
        if is_kind("enum") {
            return Ok(Some(Type::plain()));
        }
        if !is_call && self.is_cpp_namespace(qualified)? {
            return Ok(Some(Type::of(Of::Namespace(qualified.to_string()))));
        }
        if qualified == "std" {
            return Ok(Some(Type::of(Of::Namespace("std".to_string()))));
        }
        Ok((!symbols.is_empty() || !facts.is_empty()).then_some(Type::UNKNOWN))
    }

    /// `a` when only `namespace a::b` is written.
    fn is_cpp_namespace(&self, qualified: &str) -> Result<bool> {
        if self.cpp_symbols(qualified)?.iter().any(|s| s.kind == "mod") {
            return Ok(true);
        }
        let mut stmt = self.cpp_inside_stmt.borrow_mut();
        Ok(stmt.exists(params![format!("{qualified}::"), format!("{qualified}:;")])?)
    }

    /// Call of the function that `using a::make;` names.
    fn cpp_same(
        &self,
        file: i64,
        name: &str,
        facts: &[(i64, String)],
        args: &[Type],
    ) -> Result<Type> {
        let own = facts.iter().find(|(from, _)| *from == file);
        let Some((from, target)) = own.or(facts.first()) else {
            return Ok(Type::UNKNOWN);
        };
        if self.cpp.trail.is_active(*from, name) {
            return Ok(Type::UNKNOWN);
        }
        self.cpp.trail.enter(*from, name);
        let target = format!("{}()", target.trim_start_matches('='));
        let params = Params {
            of_class: &[],
            of_function: args,
        };
        let ty = self.cpp_eval(*from, &target, params);
        self.cpp.trail.leave();
        ty
    }

    /// Type described under this name: in this file, or else in the other ones when they agree.
    fn cpp_fact(
        &self,
        file: i64,
        name: &str,
        of_class: &[Type],
        of_function: &[Type],
    ) -> Result<Option<Type>> {
        let facts = self.cpp_facts(name)?;
        let own = facts.iter().filter(|(from, _)| *from == file);
        let mut others: Vec<&(i64, String)> = own.collect();
        if others.is_empty() {
            for fact in facts.iter() {
                // A function may be declared in a header in a way that was not understood.
                let is_usable = self.is_cpp_visible(file, fact.0)?
                    || match name.strip_suffix("()") {
                        Some(name) => self.type_of(fact.0, &join(name, "!"))?.is_none(),
                        None => false,
                    };
                if is_usable {
                    others.push(fact);
                }
            }
            if others.is_empty() && !facts.is_empty() {
                return Ok(Some(Type::UNKNOWN));
            }
        }
        if others.len() > MAX_HOMONYMS {
            return Ok(Some(Type::UNKNOWN));
        }
        let mut found: Option<Type> = None;
        for (from, fact) in others {
            let ty = self.cpp_declared(*from, name, fact, of_class, of_function)?;
            match &found {
                Some(other) if *other != ty => return Ok(Some(Type::UNKNOWN)),
                _ => found = Some(ty),
            }
        }
        Ok(found)
    }

    /// Follows the type `fact`, written in a file for its declaration `name`.
    fn cpp_declared(
        &self,
        file: i64,
        name: &str,
        fact: &str,
        of_class: &[Type],
        of_function: &[Type],
    ) -> Result<Type> {
        if self.cpp.trail.is_active(file, name) {
            return Ok(Type::UNKNOWN);
        }
        self.cpp.trail.enter(file, name);
        let params = Params {
            of_class,
            of_function,
        };
        let ty = self.cpp_eval(file, fact.trim_start_matches('='), params);
        self.cpp.trail.leave();
        ty
    }

    fn cpp_bases(&self, file: i64, class: &str, params: Params) -> Result<Vec<Type>> {
        let name = join(class, "^");
        let Some(bases) = self.type_of(file, &name)? else {
            return Ok(Vec::new());
        };
        let mut found = Vec::new();
        for base in bases.split('|') {
            found.push(self.cpp_declared(file, &name, base, params.of_class, &[])?);
        }
        Ok(found)
    }

    /// Type of a member of a class, or of the ones that it extends. `None` when it has none.
    fn cpp_member(
        &self,
        class: &str,
        files: &Rc<Vec<i64>>,
        class_args: &[Type],
        step: &Step,
        args: &[Type],
    ) -> Result<Option<Type>> {
        let mut classes = vec![(class.to_string(), Rc::clone(files), class_args.to_vec())];
        let mut next = 0;
        while let Some((name, files, class_args)) = classes.get(next).cloned() {
            next += 1;
            if !class_args.is_empty() && !self.cpp_facts(&join(&name, "<>"))?.is_empty() {
                // `template <> struct Pool<int>` may have other members.
                return Ok(Some(Type::UNKNOWN));
            }
            let qualified = join(&name, &step.name);
            let wanted = if step.is_call {
                format!("{qualified}()")
            } else {
                qualified.clone()
            };
            let mut found: Option<Type> = None;
            for from in files.iter() {
                let Some(fact) = self.type_of(*from, &wanted)? else {
                    continue;
                };
                let ty = self.cpp_declared(*from, &wanted, &fact, &class_args, args)?;
                match &found {
                    Some(other) if *other != ty => return Ok(Some(Type::UNKNOWN)),
                    _ => found = Some(ty),
                }
            }
            if found.is_some() {
                return Ok(found);
            }
            let symbols = self.cpp_symbols(&qualified)?;
            if symbols.iter().any(Symbol::is_class) {
                // A class declared in this one.
                return Ok(Some(Type::of(Of::Class {
                    files: self.cpp_class_files(files[0], &qualified)?,
                    name: qualified,
                    args: Rc::new(args.to_vec()),
                })));
            }
            if symbols.iter().any(|s| s.kind == "enum") {
                return Ok(Some(Type::plain()));
            }
            if name.rsplit("::").next() == Some(step.name.as_str()) {
                // `Motion` in `Motion`.
                return Ok(Some(Type::of(Of::Class {
                    name,
                    files,
                    args: Rc::new(class_args),
                })));
            }
            if !symbols.is_empty() || !self.cpp_facts(&qualified)?.is_empty() {
                return Ok(Some(Type::UNKNOWN));
            }
            for from in files.iter() {
                let params = Params {
                    of_class: &class_args,
                    of_function: &[],
                };
                for base in self.cpp_bases(*from, &name, params)? {
                    if let Of::Class { name, files, args } = base.of
                        && !classes.iter().any(|(known, ..)| *known == name)
                    {
                        classes.push((name, files, args.to_vec()));
                    }
                }
            }
        }
        Ok(None)
    }

    fn cpp_step(&self, file: i64, ty: Type, step: &Step, params: Params) -> Result<Type> {
        let less = |ty: Type| Type {
            pointers: ty.pointers - 1,
            of: ty.of,
        };
        if ty.pointers > 0 {
            return Ok(match step.name.as_str() {
                "~" | "*" | "[]" => less(ty),
                "begin" => ty,
                _ => Type::UNKNOWN,
            });
        }
        let args = self.cpp_args(file, step, params)?;
        let member = |ty: &Type, name: &str| match &ty.of {
            Of::Class {
                name: class,
                files,
                args,
            } => {
                let step = Step {
                    name: name.to_string(),
                    args: Vec::new(),
                    is_call: true,
                    takes_values: false,
                };
                let found = self.cpp_member(class, files, args, &step, &[])?;
                Ok(found.unwrap_or(Type::UNKNOWN))
            }
            _ => anyhow::Ok(Type::UNKNOWN),
        };
        match &ty.of {
            Of::Unknown => Ok(Type::UNKNOWN),
            Of::Namespace(name) => {
                let qualified = join(name, &step.name);
                Ok(
                    match self.cpp_entity(file, &qualified, step.is_call, &args)? {
                        Some(ty) => ty,
                        None if name == "std" => std_name(step, args),
                        // The repository only adds something to `namespace cv`.
                        None if !step.is_call && !self.is_cpp_name(&step.name)? => {
                            Type::outside(&qualified, args)
                        }
                        None => Type::UNKNOWN,
                    },
                )
            }
            Of::Outside {
                path,
                args: of_type,
            } => Ok(std_step(path, of_type, step, &args)),
            Of::Class {
                name,
                files,
                args: of_type,
            } => match step.name.as_str() {
                "~" => {
                    let mut ty = ty;
                    for _ in 0..MAX_ARROWS {
                        ty = match &ty.of {
                            Of::Class { .. } => member(&ty, "operator->")?,
                            Of::Outside { path, args } => {
                                return Ok(std_step(path, args, step, &[]));
                            }
                            _ => return Ok(Type::UNKNOWN),
                        };
                        if ty.pointers > 0 {
                            return Ok(less(ty));
                        }
                    }
                    Ok(Type::UNKNOWN)
                }
                "*" => member(&ty, "operator*"),
                "[]" => member(&ty, "operator[]"),
                step_name if step_name.starts_with('#') => Ok(Type::UNKNOWN),
                _ => Ok(self
                    .cpp_member(name, files, of_type, step, &args)?
                    .unwrap_or(Type::UNKNOWN)),
            },
        }
    }
}

/// Method looked for in a class.
enum Found {
    Link(Link),
    /// It can only come from outside.
    Outside,
    /// One of the classes is not known.
    Unknown,
    Nothing,
}

/// `a::b::c`, `a::b`, `a`, then the global scope.
fn levels(scope: &str) -> impl Iterator<Item = &str> {
    let mut next = Some(scope);
    std::iter::from_fn(move || {
        let level = next?;
        next = match level.rsplit_once("::") {
            Some((outer, _)) => Some(outer),
            None if level.is_empty() => None,
            None => Some(""),
        };
        Some(level)
    })
}

const SEQUENCES: &[&str] = &[
    "vector",
    "deque",
    "list",
    "forward_list",
    "array",
    "span",
    "initializer_list",
    "set",
    "multiset",
    "unordered_set",
    "unordered_multiset",
    "valarray",
    "stack",
    "queue",
    "priority_queue",
];
const MAPS: &[&str] = &["map", "multimap", "unordered_map", "unordered_multimap"];
const POINTERS: &[&str] = &["unique_ptr", "shared_ptr", "optional", "expected"];
const HOLDERS: &[&str] = &[
    "weak_ptr",
    "reference_wrapper",
    "future",
    "shared_future",
    "atomic",
];
const PLAIN_TYPES: &[&str] = &[
    "string",
    "wstring",
    "string_view",
    "u8string",
    "u16string",
    "u32string",
    "stringstream",
    "ostringstream",
    "istringstream",
    "ifstream",
    "ofstream",
    "fstream",
    "ostream",
    "istream",
    "iostream",
    "cout",
    "cerr",
    "clog",
    "cin",
    "thread",
    "jthread",
    "mutex",
    "recursive_mutex",
    "shared_mutex",
    "condition_variable",
    "regex",
    "smatch",
    "random_device",
    "mt19937",
    "mt19937_64",
    "bitset",
    "exception",
    "runtime_error",
    "logic_error",
    "invalid_argument",
    "out_of_range",
    "error_code",
    "exception_ptr",
    "locale",
    "to_string",
    "stoi",
    "stof",
    "getenv",
    "filesystem",
    "chrono",
];

/// Names that `using namespace std;` may bring.
fn is_std_name(name: &str) -> bool {
    [SEQUENCES, MAPS, POINTERS, HOLDERS, PLAIN_TYPES]
        .iter()
        .any(|names| names.contains(&name))
        || matches!(
            name,
            "pair" | "tuple" | "make_unique" | "make_shared" | "make_pair"
        )
}

/// `std::name`, or what `std::name()` gives.
fn std_name(step: &Step, args: Vec<Type>) -> Type {
    let name = step.name.as_str();
    let is_type = [SEQUENCES, MAPS, POINTERS, HOLDERS, PLAIN_TYPES]
        .iter()
        .any(|names| names.contains(&name))
        || matches!(name, "pair" | "tuple");
    if !step.is_call || is_type {
        return Type::outside(&join("std", name), args);
    }
    match name {
        "make_unique" => Type::outside("std::unique_ptr", args),
        "make_shared"
        | "dynamic_pointer_cast"
        | "static_pointer_cast"
        | "const_pointer_cast"
        | "reinterpret_pointer_cast" => {
            Type::outside("std::shared_ptr", args.into_iter().take(1).collect())
        }
        "get" | "any_cast" => match args.into_iter().next() {
            Some(ty) if ty != Type::plain() => ty,
            _ => Type::UNKNOWN,
        },
        _ => Type::UNKNOWN,
    }
}

/// Where a step leads from a type of the standard library, or of another one.
fn std_step(path: &str, args: &[Type], step: &Step, step_args: &[Type]) -> Type {
    let arg = |i: usize| args.get(i).cloned().unwrap_or(Type::UNKNOWN);
    let pair = |args: &[Type]| Type::outside("std::pair", args.iter().take(2).cloned().collect());
    let name = step.name.as_str();
    if let Some(ty) = path.strip_prefix("std::") {
        let is_iterator = matches!(
            name,
            "begin"
                | "end"
                | "cbegin"
                | "cend"
                | "rbegin"
                | "rend"
                | "find"
                | "lower_bound"
                | "upper_bound"
                | "erase"
                | "iterator"
                | "const_iterator"
                | "data"
        );
        if SEQUENCES.contains(&ty) {
            match name {
                "[]" | "at" | "front" | "back" | "top" | "emplace_back" | "emplace_front"
                | "value_type" | "reference" | "const_reference" => return arg(0),
                "insert" | "emplace" if ty.contains("set") => {
                    return pair(&[arg(0).pointed(1), Type::plain()]);
                }
                "insert" | "emplace" => return arg(0).pointed(1),
                _ if is_iterator => return arg(0).pointed(1),
                _ => {}
            }
        } else if MAPS.contains(&ty) {
            match name {
                "[]" | "at" | "mapped_type" => return arg(1),
                "value_type" => return pair(args),
                "insert" | "emplace" | "try_emplace" | "insert_or_assign" | "emplace_hint" => {
                    return pair(&[pair(args).pointed(1), Type::plain()]);
                }
                _ if is_iterator => return pair(args).pointed(1),
                _ => {}
            }
        } else if POINTERS.contains(&ty) || HOLDERS.contains(&ty) {
            match name {
                "~" | "*" if POINTERS.contains(&ty) => return arg(0),
                "[]" if ty == "unique_ptr" || ty == "shared_ptr" => return arg(0),
                "get" | "release" if ty.ends_with("_ptr") => return arg(0).pointed(1),
                "lock" if ty == "weak_ptr" => {
                    return Type::outside("std::shared_ptr", vec![arg(0)]);
                }
                "get" | "load" | "value" | "value_or" | "exchange" | "element_type" => {
                    return arg(0);
                }
                _ => {}
            }
        } else if ty == "pair" || ty == "tuple" {
            match name {
                "first" | "first_type" | "#0" => return arg(0),
                "second" | "second_type" | "#1" => return arg(1),
                _ => {
                    let index = name.strip_prefix('#').and_then(|i| i.parse().ok());
                    if let Some(index) = index {
                        return arg(index);
                    }
                }
            }
        }
    }
    let is_plain = args.iter().chain(step_args).all(Type::is_outside);
    if !is_plain {
        return Type::UNKNOWN;
    }
    if !step.is_call {
        // `chrono::seconds`, `cv::Mat`
        return Type::outside(&join(path, name), step_args.to_vec());
    }
    if path.starts_with("std::") {
        Type::plain()
    } else {
        // What a library returns may be a type that it was given.
        Type::UNKNOWN
    }
}
