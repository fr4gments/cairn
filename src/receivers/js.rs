//! JavaScript and TypeScript: modules, classes, objects, and what the standard containers hold.
//! See `extract/js_scope.rs` for the way types are written.

use std::cell::{Cell, OnceCell, RefCell};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use anyhow::Result;
use rusqlite::params;

use super::js_lib;
use super::type_expr::{Root, Step, TypeExpr};
use super::{Link, Receivers, guess};
use crate::db::{parent_dir, resolve_js_module, resolve_relative_path_checked};
use crate::extract::receiver::join;
use crate::model::Confidence;
use crate::packages::Package;
use crate::python_modules::is_inside;

/// Types kept in one type.
const MAX_TYPE_SIZE: usize = 48;
/// Declarations followed one after the other.
const MAX_DEPTH: usize = 40;

/// What is already known, for one resolution.
#[derive(Default)]
pub(super) struct Memory {
    known: RefCell<HashMap<ExprKey, Value>>,
    followed: Followed,
    modules: RefCell<HashMap<(i64, String), Module>>,
    symbols: RefCell<HashMap<Path, Rc<Vec<Symbol>>>>,
    /// Name -> what the files that are not modules declare for all the other ones.
    globals: OnceCell<HashMap<String, Vec<(i64, String)>>>,
    /// Class -> classes derived from it.
    derived: OnceCell<HashMap<Path, Vec<Path>>>,
}

/// Declarations that lead to other ones. The answers must not depend on the declaration that is
/// asked first: everything in a loop is unknown, and so is what goes too far.
#[derive(Default)]
struct Followed {
    /// With the number of declarations that were followed.
    known: RefCell<HashMap<FactKey, (Value, usize)>>,
    active: RefCell<Vec<ActiveFact>>,
    deepest: Cell<usize>,
    is_too_deep: Cell<bool>,
}

/// File, name, what its parameters stand for, and whether the name is wanted.
type FactKey = (i64, String, [Vec<Value>; 2], bool);

struct ActiveFact {
    file: i64,
    name: String,
    is_in_loop: bool,
}

impl Followed {
    fn is_empty(&self) -> bool {
        self.active.borrow().is_empty()
    }

    fn follow(&self, key: FactKey, find: impl FnOnce() -> Result<Value>) -> Result<Value> {
        let depth = self.active.borrow().len();
        if depth == 0 {
            self.is_too_deep.set(false);
        }
        if let Some((value, height)) = self.known.borrow().get(&key)
            && depth + height <= MAX_DEPTH
        {
            self.deepest.set(self.deepest.get().max(depth + height));
            return Ok(value.clone());
        }
        let place = {
            let active = self.active.borrow();
            active
                .iter()
                .position(|fact| (fact.file, &fact.name) == (key.0, &key.1))
        };
        if let Some(place) = place {
            for fact in &mut self.active.borrow_mut()[place..] {
                fact.is_in_loop = true;
            }
            return Ok(Value::Unknown);
        }
        if depth >= MAX_DEPTH {
            self.is_too_deep.set(true);
        }
        if self.is_too_deep.get() {
            return Ok(Value::Unknown);
        }
        let deepest = self.deepest.replace(depth + 1);
        self.active.borrow_mut().push(ActiveFact {
            file: key.0,
            name: key.1.clone(),
            is_in_loop: false,
        });
        let value = find();
        let is_in_loop = self
            .active
            .borrow_mut()
            .pop()
            .is_some_and(|fact| fact.is_in_loop);
        let height = self.deepest.get() - depth;
        self.deepest.set(self.deepest.get().max(deepest));
        if is_in_loop || self.is_too_deep.get() {
            value?;
            if !self.is_too_deep.get() {
                self.known
                    .borrow_mut()
                    .insert(key, (Value::Unknown, height));
            }
            return Ok(Value::Unknown);
        }
        let value = value?;
        self.known.borrow_mut().insert(key, (value.clone(), height));
        Ok(value)
    }
}

/// File, expression, and whether the name is wanted.
type ExprKey = (i64, String, bool);

/// File and qualified name.
type Path = (i64, String);

#[derive(Debug, Clone)]
struct Symbol {
    id: i64,
    kind: String,
    is_declaration: bool,
}

#[derive(Debug, Clone, Copy, PartialEq)]
enum Module {
    File(i64),
    /// A package, or something that is not code.
    Outside,
    Node,
    Unknown,
}

/// What an expression gives. A class and its instances are the same thing here.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Value {
    Unknown,
    /// Not in the repository: `Array`, `document`. In quotes, something of a package: what it
    /// gives may come from what it receives.
    Outside {
        name: Rc<str>,
        args: Rc<Vec<Value>>,
    },
    Module(i64),
    /// Declaration of a file: a class, a function, an object...
    Decl {
        file: i64,
        path: Rc<str>,
        args: Rc<Vec<Value>>,
    },
    /// One of these, or all of them at once.
    Many {
        is_union: bool,
        of: Rc<Vec<Value>>,
    },
}

impl Value {
    pub fn outside(name: &str, args: Vec<Value>) -> Self {
        let value = Self::Outside {
            name: Rc::from(name),
            args: Rc::new(args),
        };
        if value.size() > MAX_TYPE_SIZE {
            return Self::Unknown;
        }
        value
    }

    /// Something without any method of the repository.
    pub fn lib() -> Self {
        Self::outside("lib", Vec::new())
    }

    fn decl(file: i64, path: &str, args: &Rc<Vec<Value>>) -> Self {
        Self::Decl {
            file,
            path: Rc::from(path),
            args: Rc::clone(args),
        }
    }

    pub fn many(is_union: bool, parts: Vec<Value>) -> Self {
        let mut kept: Vec<Value> = Vec::new();
        for part in parts {
            let parts = match part {
                Self::Many { is_union: same, of } if same == is_union => of.to_vec(),
                part => vec![part],
            };
            for part in parts {
                if !kept.contains(&part) {
                    kept.push(part);
                }
            }
        }
        if kept.len() == 1 {
            return kept.remove(0);
        }
        let value = Self::Many {
            is_union,
            of: Rc::new(kept),
        };
        if value.size() > MAX_TYPE_SIZE {
            return Self::Unknown;
        }
        value
    }

    fn parts(&self) -> &[Value] {
        match self {
            Self::Outside { args, .. } | Self::Decl { args, .. } => args,
            Self::Many { of, .. } => of,
            _ => &[],
        }
    }

    fn size(&self) -> usize {
        1 + self.parts().iter().map(Self::size).sum::<usize>()
    }

    /// Made only of what is outside of the repository.
    pub fn is_outside(&self) -> bool {
        matches!(self, Self::Outside { .. }) && self.parts().iter().all(Self::is_outside)
    }
}

/// What the parameters of the types stand for.
#[derive(Clone, Copy)]
struct Params<'p> {
    of_class: &'p [Value],
    of_function: &'p [Value],
}

const NO_PARAMS: Params = Params {
    of_class: &[],
    of_function: &[],
};

/// Member of a class or of an object.
enum Found {
    Value(Value),
    /// It comes from a base that is not in the repository.
    Outside,
    Unknown,
}

impl Receivers<'_> {
    pub(super) fn resolve_js(
        &self,
        file: i64,
        dst_name: &str,
        receiver: &str,
        by_name_only: Link,
    ) -> Result<Link> {
        if let Some(callee) = receiver.strip_prefix('=') {
            let value = self.js_eval(file, callee, NO_PARAMS, true)?;
            if let Value::Outside { name, .. } = &value
                && callee.rsplit(['@', '/']).next() == Some(&**name)
                && !js_lib::is_global(name)
                && let Some(id) = by_name_only.0
                && !self.is_js_method(id)?
            {
                // Declared nowhere: some tools import the names by themselves.
                return Ok(guess(by_name_only));
            }
            return self.js_link(&value, by_name_only);
        }
        let member = dst_name.rsplit("::").next().unwrap_or(dst_name);
        let (receiver, is_qualified) = match receiver.strip_suffix("::") {
            Some(owner) => (owner, true),
            None => (receiver, false),
        };
        let owner = self.js_eval(file, receiver, NO_PARAMS, false)?;
        let step = Step::member(member);
        let value = self.js_step(file, &owner, &step, NO_PARAMS, true)?;
        let link = self.js_link(&value, by_name_only)?;
        if !is_qualified && link.2 == Confidence::Exact && self.is_js_overridden(&owner, member)? {
            return Ok(guess(link));
        }
        Ok(link)
    }

    fn is_js_method(&self, symbol: i64) -> Result<bool> {
        let mut stmt = self.js_kind_stmt.borrow_mut();
        Ok(stmt.query_row(params![symbol], |r| r.get::<_, String>(0))? == "method")
    }

    fn js_link(&self, value: &Value, by_name_only: Link) -> Result<Link> {
        const UNRESOLVED: Link = (None, None, Confidence::Unresolved);
        const EXTERNAL: Link = (None, None, Confidence::External);
        Ok(match value {
            Value::Unknown | Value::Module(_) => guess(by_name_only),
            // A function that has no name of its own.
            Value::Outside { name, .. } if &**name == "fn" => UNRESOLVED,
            Value::Outside { .. } => EXTERNAL,
            Value::Decl { file, path, .. } => {
                let symbols = self.js_symbols(*file, path)?;
                let symbols: Vec<&Symbol> = symbols
                    .iter()
                    .filter(|s| !matches!(s.kind.as_str(), "interface" | "type"))
                    .collect();
                let defined: Vec<&&Symbol> = symbols.iter().filter(|s| !s.is_declaration).collect();
                match (&defined[..], symbols.first()) {
                    (_, None) => UNRESOLVED,
                    ([only], _) => (Some(only.id), None, Confidence::Exact),
                    // The signatures of one function.
                    ([], Some(first)) => (Some(first.id), None, Confidence::Exact),
                    ([first, ..], _) => (Some(first.id), None, Confidence::Ambiguous),
                }
            }
            Value::Many { of, .. } => {
                let mut found: Option<Link> = None;
                let mut is_certain = true;
                let mut is_outside = true;
                for part in of.iter() {
                    let link = self.js_link(part, UNRESOLVED)?;
                    match link {
                        (Some(_), ..) => {
                            is_certain &= link.2 == Confidence::Exact
                                && found.as_ref().is_none_or(|other| *other == link);
                            found = found.or(Some(link));
                        }
                        (.., Confidence::External) => {}
                        _ => {
                            is_outside = false;
                            is_certain &= !matches!(part, Value::Unknown);
                        }
                    }
                }
                match found {
                    Some(link) if is_certain => link,
                    Some(link) => guess(link),
                    None if is_outside => EXTERNAL,
                    None if is_certain => UNRESOLVED,
                    None => guess(by_name_only),
                }
            }
        })
    }

    /// Symbols of a file with this path; `inner@12` is the one of line 12, `inner@12::run` is in it.
    fn js_symbols(&self, file: i64, path: &str) -> Result<Rc<Vec<Symbol>>> {
        let key = (file, path.to_string());
        if let Some(symbols) = self.js.symbols.borrow().get(&key) {
            return Ok(Rc::clone(symbols));
        }
        let (name, line, owner_line) = match path.rsplit_once('@') {
            Some((name, place)) => match place.split_once("::") {
                Some((line, member)) => (join(name, member), None, line.parse::<i64>().ok()),
                None => (name.to_string(), place.parse::<i64>().ok(), None),
            },
            None => (path.to_string(), None, None),
        };
        let symbols: Vec<Symbol> = {
            let mut stmt = self.js_symbol_stmt.borrow_mut();
            stmt.query_map(params![file, name, line, owner_line], |r| {
                Ok(Symbol {
                    id: r.get(0)?,
                    kind: r.get(1)?,
                    is_declaration: r.get(2)?,
                })
            })?
            .collect::<rusqlite::Result<_>>()?
        };
        let symbols = Rc::new(symbols);
        self.js
            .symbols
            .borrow_mut()
            .insert(key, Rc::clone(&symbols));
        Ok(symbols)
    }

    /// `keeps_name`: `make` is wanted, rather than what it holds.
    fn js_eval(&self, file: i64, expr: &str, params: Params, keeps_name: bool) -> Result<Value> {
        let expr = expr.strip_prefix('=').unwrap_or(expr);
        if !self.js.followed.is_empty() {
            return self.js_walk(file, &TypeExpr::parse(expr), params, keeps_name);
        }
        let key = (file, expr.to_string(), keeps_name);
        if let Some(value) = self.js.known.borrow().get(&key) {
            return Ok(value.clone());
        }
        let value = self.js_walk(file, &TypeExpr::parse(expr), params, keeps_name)?;
        self.js.known.borrow_mut().insert(key, value.clone());
        Ok(value)
    }

    fn js_walk(
        &self,
        file: i64,
        expr: &TypeExpr,
        params: Params,
        keeps_name: bool,
    ) -> Result<Value> {
        let mut steps = &expr.steps[..];
        let keeps = |steps: &[Step]| keeps_name && steps.is_empty();
        let mut value = match &expr.root {
            Root::Unknown => Value::Unknown,
            Root::Param(param) => {
                let (values, index) = match param.strip_prefix('T') {
                    Some(index) => (params.of_class, index),
                    None => (params.of_function, param.trim_start_matches('F')),
                };
                let value = index.parse::<usize>().ok().and_then(|i| values.get(i));
                value.cloned().unwrap_or(Value::Unknown)
            }
            Root::Outside => match steps.split_first() {
                Some((first, rest)) => {
                    steps = rest;
                    // `const Motion = other || class { ... }`
                    let keeps = keeps(steps) && matches!(first.name.as_str(), "|" | "&" | "=");
                    let args = first
                        .args
                        .iter()
                        .map(|arg| self.js_walk(file, arg, params, keeps))
                        .collect::<Result<Vec<_>>>()?;
                    match first.name.as_str() {
                        "|" => Value::many(true, args),
                        "&" => Value::many(false, args),
                        "?" => match &args[..] {
                            // In the class itself: `motion.at()` where `motion: T`.
                            [Value::Unknown, any] if self.js.followed.is_empty() => any.clone(),
                            [given, ..] => given.clone(),
                            [] => Value::Unknown,
                        },
                        "=" => {
                            let mut args = args;
                            if keeps {
                                args.push(Value::Unknown);
                            }
                            Value::many(true, args)
                        }
                        name => Value::outside(name, args),
                    }
                }
                None => Value::Unknown,
            },
            Root::Import(module) => {
                let is_default = steps.first().is_some_and(|step| step.name == "default");
                match self.js_module(file, module)? {
                    Module::Unknown => Value::Unknown,
                    Module::Node => Value::lib(),
                    Module::Outside => Value::outside(&format!("\"{module}\""), Vec::new()),
                    // `module.exports = Motion;`
                    Module::File(other) if self.type_of(other, "^=")?.is_some() => {
                        if is_default {
                            steps = &steps[1..];
                        }
                        self.js_fact(other, "^=", NO_PARAMS, keeps(steps))?
                            .unwrap_or(Value::Unknown)
                    }
                    Module::File(other) => Value::Module(other),
                }
            }
            Root::Scope(scope) => match steps.split_first() {
                Some((first, rest)) => {
                    steps = rest;
                    // `window.motion`
                    let shared = match rest.split_first() {
                        Some((next, rest))
                            if matches!(
                                first.name.as_str(),
                                "window" | "globalThis" | "self" | "global"
                            ) =>
                        {
                            let args = Rc::new(self.js_args(file, next, params)?);
                            let shared = self.js_shared(file, next, &args, keeps(rest))?;
                            shared.map(|value| (value, rest))
                        }
                        _ => None,
                    };
                    match shared {
                        Some((value, rest)) => {
                            steps = rest;
                            value
                        }
                        None => self.js_name(file, scope, first, params, keeps(steps))?,
                    }
                }
                None => Value::Unknown,
            },
        };
        while let Some((step, rest)) = steps.split_first() {
            steps = rest;
            if value == Value::Unknown {
                break;
            }
            value = self.js_step(file, &value, step, params, keeps(steps))?;
        }
        Ok(value)
    }

    fn js_args(&self, file: i64, step: &Step, params: Params) -> Result<Vec<Value>> {
        step.args
            .iter()
            .map(|arg| {
                // `const Motion: Maker<Motion>`: the interface, and not the constant again.
                if let (Root::Scope(scope), [only]) = (&arg.root, &arg.steps[..])
                    && !only.is_call
                    && self.is_js_interface(file, &join(scope, &only.name))?
                {
                    let args = Rc::new(self.js_args(file, only, params)?);
                    return Ok(Value::decl(file, &join(scope, &only.name), &args));
                }
                self.js_walk(file, arg, params, false)
            })
            .collect()
    }

    fn is_js_interface(&self, file: i64, path: &str) -> Result<bool> {
        let symbols = self.js_symbols(file, path)?;
        Ok(symbols.iter().any(|symbol| symbol.kind == "interface"))
    }

    /// What a name means at the top of a file, or in the namespace `scope`.
    fn js_name(
        &self,
        file: i64,
        scope: &str,
        step: &Step,
        params: Params,
        keeps_name: bool,
    ) -> Result<Value> {
        if let Some((function, place)) = split_param(&step.name) {
            let function = self.js_name(file, scope, &Step::member(function), params, true)?;
            let args = self.js_args(file, step, params)?;
            return self.js_param(&function, place, &args);
        }
        if let Some(name) = step.name.strip_prefix('~') {
            let args = self.js_args(file, step, params)?;
            return self.js_named_class(file, name, args);
        }
        let args = match step.name.starts_with('{') {
            // An object type sees the parameters of the type that holds it.
            true => Rc::new(params.of_class.to_vec()),
            false => Rc::new(self.js_args(file, step, params)?),
        };
        let mut level = scope;
        loop {
            let path = join(level, &step.name);
            if let Some(value) = self.js_place(file, &path, step, &args, keeps_name)? {
                return Ok(value);
            }
            if level.is_empty() {
                break;
            }
            level = level.rsplit_once("::").map_or("", |(level, _)| level);
        }
        if step.name == "^=" {
            return Ok(Value::Module(file));
        }
        if self.type_of(file, "!")?.is_some() {
            return Ok(Value::Unknown);
        }
        if let Some(value) = self.js_shared(file, step, &args, keeps_name)? {
            return Ok(value);
        }
        if step.name == "ReturnType" {
            let function = args.first().cloned().unwrap_or(Value::Unknown);
            return self.js_call(&function, &Step::member("!"), &[], false);
        }
        let value = js_lib::named(
            &step.name,
            if step.is_call {
                Vec::new()
            } else {
                args.to_vec()
            },
        );
        if step.is_call {
            return self.js_call(&value, step, &args, keeps_name);
        }
        Ok(value)
    }

    /// What another file declares for all of them.
    fn js_shared(
        &self,
        file: i64,
        step: &Step,
        args: &Rc<Vec<Value>>,
        keeps_name: bool,
    ) -> Result<Option<Value>> {
        let Some(places) = self.js_globals()?.get(&step.name) else {
            return Ok(None);
        };
        let dir = parent_dir(self.path_of(file));
        let near: Vec<_> = places
            .iter()
            .filter(|(other, _)| parent_dir(self.path_of(*other)) == dir)
            .collect();
        let place = match (&places[..], &near[..]) {
            ([only], _) => only,
            (_, [only]) => *only,
            _ => return Ok(Some(Value::Unknown)),
        };
        let value = self.js_place(place.0, &place.1, step, args, keeps_name)?;
        Ok(Some(value.unwrap_or(Value::Unknown)))
    }

    /// The class that a comment names, when there is only one.
    fn js_named_class(&self, file: i64, name: &str, args: Vec<Value>) -> Result<Value> {
        if js_lib::is_container(name) {
            return Ok(js_lib::named(name, args));
        }
        let mut stmt = self.js_class_stmt.borrow_mut();
        let files: Vec<i64> = stmt
            .query_map(params![name], |r| r.get(0))?
            .collect::<rusqlite::Result<_>>()?;
        let own = files.iter().find(|other| **other == file);
        Ok(match (own, &files[..]) {
            (Some(only), _) | (None, [only]) => Value::decl(*only, name, &Rc::new(args)),
            _ => Value::Unknown,
        })
    }

    /// Declaration `path` of a file, or what it holds.
    fn js_place(
        &self,
        file: i64,
        path: &str,
        step: &Step,
        args: &Rc<Vec<Value>>,
        keeps_name: bool,
    ) -> Result<Option<Value>> {
        if step.is_call {
            let none = Rc::new(Vec::new());
            let function = self.js_held(file, path, &none, true)?;
            return function
                .map(|function| self.js_call(&function, step, args, keeps_name))
                .transpose();
        }
        self.js_held(file, path, args, keeps_name)
    }

    fn js_held(
        &self,
        file: i64,
        path: &str,
        args: &Rc<Vec<Value>>,
        keeps_name: bool,
    ) -> Result<Option<Value>> {
        let fact = self.type_of(file, path)?;
        let is_other_name = fact
            .as_ref()
            .is_some_and(|fact| fact.starts_with(['"', '=']));
        let is_called = |symbol: &Symbol| !matches!(symbol.kind.as_str(), "type" | "interface");
        if fact.is_some()
            && (is_other_name || !keeps_name || !self.js_symbols(file, path)?.iter().any(is_called))
        {
            let params = Params {
                of_class: args,
                of_function: &[],
            };
            let held = self.js_fact(file, path, params, keeps_name)?;
            if keeps_name || !self.is_js_interface(file, path)? {
                return Ok(held);
            }
            // `interface Motion { ... }` and `const Motion: MotionMaker`, both at once.
            let mut both = vec![Value::decl(file, path, args)];
            both.extend(held.filter(|value| *value != Value::Unknown));
            return Ok(Some(Value::many(false, both)));
        }
        // An object without a name, or a function that a function keeps in a variable.
        let is_object = path.starts_with('{') && path.ends_with('}');
        if is_object || is_local(path) || !self.js_symbols(file, path)?.is_empty() {
            return Ok(Some(Value::decl(file, path, args)));
        }
        Ok(None)
    }

    /// The type that a file gives to `name`.
    fn js_fact(
        &self,
        file: i64,
        name: &str,
        params: Params,
        keeps_name: bool,
    ) -> Result<Option<Value>> {
        let Some(ty) = self.type_of(file, name)? else {
            return Ok(None);
        };
        let given = [params.of_class.to_vec(), params.of_function.to_vec()];
        let key = (file, name.to_string(), given, keeps_name);
        let value = self.js.followed.follow(key, || {
            if ty.starts_with(['"', '=']) && !params.of_class.is_empty() {
                // `import type { Motion }`, then `Motion<T>`.
                let mut expr = TypeExpr::parse(ty.trim_start_matches('='));
                expr.hand_params(params.of_class.len());
                return self.js_walk(file, &expr, params, keeps_name);
            }
            self.js_eval(file, &ty, params, keeps_name)
        });
        value.map(Some)
    }

    /// What the call of `function` gives.
    fn js_call(
        &self,
        function: &Value,
        step: &Step,
        args: &[Value],
        keeps_name: bool,
    ) -> Result<Value> {
        let value = self.js_returned(function, step, args, keeps_name)?;
        // `make()()`: calls the function that it gives, not the class of the object that it gives.
        if keeps_name
            && let Value::Decl { file, path, .. } = &value
            && self.is_js_container(*file, path)?
        {
            return Ok(Value::outside("fn", Vec::new()));
        }
        Ok(value)
    }

    fn js_returned(
        &self,
        function: &Value,
        step: &Step,
        args: &[Value],
        keeps_name: bool,
    ) -> Result<Value> {
        Ok(match function {
            Value::Unknown | Value::Module(_) => Value::Unknown,
            Value::Decl {
                file,
                path,
                args: of_class,
            } => {
                let params = Params {
                    of_class,
                    of_function: args,
                };
                if let Some(value) =
                    self.js_fact(*file, &format!("{path}()"), params, keeps_name)?
                {
                    return Ok(value);
                }
                // `const make = other;`
                match self.js_fact(*file, path, params, false)? {
                    Some(Value::Decl { .. }) | None => Value::Unknown,
                    Some(held) => self.js_call(&held, step, args, keeps_name)?,
                }
            }
            Value::Outside { name, args: of } if &**name == "fn" => {
                of.first().cloned().unwrap_or(Value::Unknown)
            }
            Value::Outside { name, .. } => {
                let is_package = name.starts_with('"');
                if !args.iter().all(Value::is_outside) || is_package && step.takes_values {
                    Value::Unknown
                } else if is_package {
                    function.clone()
                } else {
                    Value::lib()
                }
            }
            Value::Many { is_union, of } => {
                let values = of
                    .iter()
                    .map(|part| self.js_call(part, step, args, keeps_name));
                Value::many(*is_union, values.collect::<Result<_>>()?)
            }
        })
    }

    fn js_step(
        &self,
        file: i64,
        value: &Value,
        step: &Step,
        params: Params,
        keeps_name: bool,
    ) -> Result<Value> {
        if let Some(param) = step.name.strip_prefix("#.") {
            return self.js_given(value, param);
        }
        if let Value::Many { is_union, of } = value {
            let mut values = Vec::new();
            for part in of.iter() {
                values.push(self.js_step(file, part, step, params, keeps_name)?);
            }
            if !is_union {
                // Something that only one of them has.
                values.retain(|value| *value != Value::Unknown);
                if values.is_empty() || of.contains(&Value::Unknown) {
                    return Ok(Value::Unknown);
                }
                if values.iter().any(|value| !value.is_outside()) {
                    values.retain(|value| !value.is_outside());
                }
            }
            return Ok(Value::many(*is_union, values));
        }
        match step.name.as_str() {
            "await" if !step.is_call => return Ok(js_lib::awaited(value)),
            "!" => return self.js_call(value, step, &[], keeps_name),
            // An object is not something to call.
            "new" if keeps_name => return Ok(Value::outside("fn", Vec::new())),
            "new" => return Ok(value.clone()),
            "^" => {
                let Value::Decl { file, path, args } = value else {
                    return Ok(Value::Unknown);
                };
                let params = Params {
                    of_class: args,
                    of_function: &[],
                };
                let bases = self.js_bases(*file, path, params)?;
                return Ok(match bases {
                    Some(base) if base.is_outside() => Value::outside("base", Vec::new()),
                    base => base.unwrap_or(Value::Unknown),
                });
            }
            _ => {}
        }
        if let Some((function, place)) = split_param(&step.name) {
            if let (Value::Outside { name, args }, Some((_, param))) =
                (value, place.split_once('.'))
                && &**name != "fn"
            {
                let param = param.parse().unwrap_or(usize::MAX);
                return Ok(js_lib::callback_param(name, args, function, param));
            }
            let function = self.js_step(file, value, &Step::member(function), params, true)?;
            let args = self.js_args(file, step, params)?;
            return self.js_param(&function, place, &args);
        }
        let args = self.js_args(file, step, params)?;
        let member = match value {
            Value::Outside { name, args: of } => {
                let member = js_lib::member(name, of, &step.name, step.is_call);
                let may_be_inside = step.is_call
                    && (name.starts_with('"') && step.takes_values
                        || !args.iter().all(Value::is_outside));
                return Ok(if may_be_inside && member.is_outside() {
                    Value::Unknown
                } else {
                    member
                });
            }
            Value::Module(module) => {
                let none = Rc::new(Vec::new());
                let args = if step.is_call {
                    &none
                } else {
                    &Rc::new(args.clone())
                };
                self.js_export(*module, &step.name, args, keeps_name || step.is_call)?
            }
            Value::Decl {
                file,
                path,
                args: of,
            } => {
                let keeps_name = keeps_name || step.is_call;
                match self.js_member(*file, path, of, &step.name, keeps_name)? {
                    Found::Value(value) => Some(value),
                    // It may give back the object that it is called on.
                    Found::Outside if step.is_call => None,
                    Found::Outside if keeps_name => Some(Value::lib()),
                    Found::Outside | Found::Unknown => None,
                }
            }
            _ => None,
        };
        let member = member.unwrap_or(Value::Unknown);
        if step.is_call {
            return self.js_call(&member, step, &args, keeps_name);
        }
        Ok(member)
    }

    /// What `function` receives at this place: `0`, or `0.1` for the second parameter of the
    /// function that it receives there.
    fn js_param(&self, function: &Value, place: &str, args: &[Value]) -> Result<Value> {
        let (place, param) = match place.split_once('.') {
            Some((place, param)) => (place, Some(param)),
            None => (place, None),
        };
        let ty = match function {
            Value::Decl {
                file,
                path,
                args: of_class,
            } => {
                let params = Params {
                    of_class,
                    of_function: args,
                };
                self.js_fact(*file, &format!("{path}#{place}"), params, false)?
                    .unwrap_or(Value::Unknown)
            }
            other => self.js_given(other, place)?,
        };
        match param {
            Some(param) => self.js_given(&ty, param),
            None => Ok(ty),
        }
    }

    /// Parameter `param` of a function of type `ty`.
    fn js_given(&self, ty: &Value, param: &str) -> Result<Value> {
        let is_function = |ty: &Value| matches!(ty, Value::Outside { name, .. } if &**name == "fn");
        Ok(match ty {
            Value::Outside { args, .. } if is_function(ty) => {
                let place = param.parse::<usize>().map_or(usize::MAX, |i| i + 1);
                args.get(place).cloned().unwrap_or(Value::Unknown)
            }
            Value::Decl { .. } => self.js_param(ty, param, &[])?,
            Value::Many { of, .. } => {
                // `Step | StepOptions`: only one of them is a function.
                let mut given = Vec::new();
                for part in of.iter().filter(|part| is_function(part)) {
                    given.push(self.js_given(part, param)?);
                }
                match given.is_empty() {
                    true => Value::Unknown,
                    false => Value::many(true, given),
                }
            }
            // `React.FC<Props>`
            Value::Outside { name, args } if &**name == "\"react\"" && param == "0" => {
                args.first().cloned().unwrap_or(Value::Unknown)
            }
            _ => Value::Unknown,
        })
    }

    /// What a class or an interface extends.
    fn js_bases(&self, file: i64, path: &str, params: Params) -> Result<Option<Value>> {
        let name = join(path, "^");
        let bases = self.js_fact(file, &name, params, false)?;
        if bases != Some(Value::Unknown) {
            return Ok(bases);
        }
        // `class Motion<T> extends Base<Part<Motion<T>>>`: the class is known, not its arguments.
        let fact = self.type_of(file, &name)?.unwrap_or_default();
        let mut expr = TypeExpr::parse(&fact);
        expr.forget_params();
        self.js_walk(file, &expr, NO_PARAMS, false).map(Some)
    }

    fn js_member(
        &self,
        file: i64,
        path: &Rc<str>,
        args: &Rc<Vec<Value>>,
        name: &str,
        keeps_name: bool,
    ) -> Result<Found> {
        if matches!(name, "bind") && !self.is_js_container(file, path)? {
            // Gives the same function.
            let function = Value::decl(file, path, args);
            return Ok(Found::Value(Value::outside("fn", vec![function])));
        }
        let mut is_unknown = false;
        let mut is_outside = false;
        // `[name: string]: Motion`
        let mut any_member = None;
        let mut owners = vec![(file, Rc::clone(path), Rc::clone(args))];
        let mut next = 0;
        while let Some((file, path, args)) = owners.get(next).cloned() {
            next += 1;
            if let Some(value) = self.js_held(file, &join(&path, name), &args, keeps_name)? {
                return Ok(Found::Value(value));
            }
            // `module.exports = make; module.exports.other = other;`
            if self.type_of(file, "^=")?.is_some_and(|ty| ty[1..] == *path)
                && let Some(value) =
                    self.js_fact(file, &format!("^{name}"), NO_PARAMS, keeps_name)?
            {
                return Ok(Found::Value(value));
            }
            if any_member.is_none() {
                any_member = self.js_held(file, &join(&path, "[]"), &args, false)?;
            }
            let params = Params {
                of_class: &args,
                of_function: &[],
            };
            let bases = self.js_bases(file, &path, params)?;
            let bases = match bases {
                Some(Value::Many { of, .. }) => of.to_vec(),
                Some(base) => vec![base],
                None => Vec::new(),
            };
            for base in bases {
                match base {
                    Value::Decl { file, path, args } => {
                        let is_known = owners.iter().any(|(f, p, _)| *f == file && *p == path);
                        if !is_known {
                            owners.push((file, path, args));
                        }
                    }
                    Value::Module(module) => {
                        let none = Rc::new(Vec::new());
                        if let Some(value) = self.js_export(module, name, &none, keeps_name)? {
                            return Ok(Found::Value(value));
                        }
                    }
                    Value::Outside { .. } => is_outside = true,
                    _ => is_unknown = true,
                }
            }
        }
        if is_unknown {
            return Ok(Found::Unknown);
        }
        if let Some(value) = any_member {
            return Ok(Found::Value(value));
        }
        let is_enum = self
            .js_symbols(file, path)?
            .iter()
            .any(|symbol| symbol.kind == "enum");
        Ok(if is_outside || is_enum {
            Found::Outside
        } else {
            Found::Unknown
        })
    }

    /// Something that has members of its own, unlike a function.
    fn is_js_container(&self, file: i64, path: &str) -> Result<bool> {
        let symbols = self.js_symbols(file, path)?;
        Ok(!is_local(path)
            && !symbols
                .iter()
                .any(|symbol| matches!(symbol.kind.as_str(), "fn" | "method")))
    }

    /// What a module exports under this name.
    fn js_export(
        &self,
        module: i64,
        name: &str,
        args: &Rc<Vec<Value>>,
        keeps_name: bool,
    ) -> Result<Option<Value>> {
        let exported = format!("^{name}");
        let params = Params {
            of_class: args,
            of_function: &[],
        };
        let mut modules = vec![module];
        let mut next = 0;
        while let Some(&module) = modules.get(next) {
            next += 1;
            if let Some(value) = self.js_fact(module, &exported, params, keeps_name)? {
                return Ok(Some(value));
            }
            if name == "default" {
                break;
            }
            if let Some(value) = self.js_held(module, name, args, keeps_name)? {
                return Ok(Some(value));
            }
            // `export * from './motion.js';`
            let others = self.type_of(module, "^*")?;
            for other in others.iter().flat_map(|others| others.split('|')) {
                if let Module::File(other) = self.js_module(module, other.trim_matches('"'))?
                    && !modules.contains(&other)
                {
                    modules.push(other);
                }
            }
        }
        Ok(None)
    }

    /// Where an import leads.
    fn js_module(&self, file: i64, name: &str) -> Result<Module> {
        let key = (file, name.to_string());
        if let Some(module) = self.js.modules.borrow().get(&key) {
            return Ok(*module);
        }
        let module = self.find_js_module(file, name)?;
        self.js.modules.borrow_mut().insert(key, module);
        Ok(module)
    }

    fn find_js_module(&self, file: i64, name: &str) -> Result<Module> {
        let from = self.path_of(file);
        let language = self.language(file);
        let open = |path: &str| resolve_js_module(path, language, self.file_by_path);
        let is_asset = [
            ".json", ".css", ".scss", ".svg", ".png", ".jpg", ".wasm", ".txt",
        ]
        .iter()
        .any(|extension| name.ends_with(extension));
        if name.starts_with("./") || name.starts_with("../") || matches!(name, "." | "..") {
            let path = resolve_relative_path_checked(from, name);
            return Ok(match path.and_then(|path| open(&path)) {
                Some(found) => Module::File(found),
                None if is_asset => Module::Node,
                None => Module::Unknown,
            });
        }
        if name.starts_with("node:") {
            return Ok(Module::Node);
        }
        if is_asset || name.contains(':') {
            return Ok(Module::Outside);
        }
        let packages = self.packages_of("javascript")?;
        let open_any = |places: &str| places.split('|').find_map(open);
        // `"@/*": ["src/*"]`, in the closest configuration that has it.
        let mut aliases: Vec<(usize, usize, String)> = Vec::new();
        for package in packages.iter().filter(|p| is_inside(from, &p.dir)) {
            let Some(places) = package.path.strip_prefix('=') else {
                continue;
            };
            let (prefix, suffix) = package.name.split_once('*').unwrap_or((&package.name, ""));
            let middle = match package.name.contains('*') {
                true => name
                    .strip_prefix(prefix)
                    .and_then(|rest| rest.strip_suffix(suffix)),
                false => (package.name == name).then_some(""),
            };
            if let Some(middle) = middle {
                let places = places.replace('*', middle);
                aliases.push((package.dir.len(), prefix.len(), places));
            }
        }
        aliases.sort_by_key(|(dir, prefix, _)| std::cmp::Reverse((*dir, *prefix)));
        if let Some(found) = aliases.iter().find_map(|(.., places)| open_any(places)) {
            return Ok(Module::File(found));
        }
        // Folders around the file, the closest first.
        let folders = || {
            std::iter::successors(Some(parent_dir(from)), |dir| {
                (!dir.is_empty()).then(|| parent_dir(dir))
            })
        };
        if let Some(rest) = name.strip_prefix("$lib") {
            // The one of SvelteKit, declared in a file that it generates.
            let found = folders().find_map(|dir| open(&join_path(dir, &format!("src/lib{rest}"))));
            return Ok(found.map_or(Module::Unknown, Module::File));
        }
        // Packages of the repository: the one that is installed the closest, or the only one.
        let mut own: Vec<(usize, &Package, &str)> = Vec::new();
        for package in &packages {
            let rest = name.strip_prefix(package.name.as_str());
            let is_there = !package.path.is_empty() && !package.path.starts_with('=');
            if let Some(rest) = rest.filter(|r| is_there && (r.is_empty() || r.starts_with('/'))) {
                let installed = package.dir.strip_suffix(package.name.as_str());
                let place = installed.and_then(|dir| dir.strip_suffix("node_modules/"));
                let place = place.map(|dir| dir.trim_end_matches('/'));
                let depth = match place {
                    Some(place) if is_inside(from, place) => place.len() + 1,
                    _ => 0,
                };
                own.push((depth, package, rest.trim_start_matches('/')));
            }
        }
        let closest = own.iter().map(|(depth, ..)| *depth).max().unwrap_or(0);
        own.retain(|(depth, ..)| *depth == closest);
        if let [(_, package, inside)] = own[..] {
            let found = if inside.is_empty() {
                open_any(&package.path)
            } else {
                open(&join_path(&package.dir, inside))
                    .or_else(|| open(&join_path(&package.dir, &format!("src/{inside}"))))
            };
            return Ok(found.map_or(Module::Unknown, Module::File));
        }
        let is_own = !own.is_empty();
        if is_own || name.starts_with(['@', '~', '#', '$', '/']) && !is_package_name(name) {
            return Ok(Module::Unknown);
        }
        if js_lib::is_node_module(name) {
            return Ok(Module::Node);
        }
        let is_declared = packages.iter().any(|package| {
            package.path.is_empty()
                && name
                    .strip_prefix(package.name.as_str())
                    .is_some_and(|rest| rest.is_empty() || rest.starts_with('/'))
        });
        if !is_declared && folders().any(|dir| open(&join_path(dir, name)).is_some()) {
            // Some tools look for the imports in the folders of the project.
            return Ok(Module::Unknown);
        }
        Ok(Module::Outside)
    }

    fn js_globals(&self) -> Result<&HashMap<String, Vec<(i64, String)>>> {
        if let Some(globals) = self.js.globals.get() {
            return Ok(globals);
        }
        let mut stmt = self.conn.prepare(
            "WITH scripts AS (
                SELECT f.id, f.path FROM types t JOIN files f ON f.id = t.file_id
                WHERE t.name = '*' AND f.language IN ('javascript', 'typescript'))
             SELECT s.path, s.id, y.qualified_name, y.qualified_name FROM scripts s
                JOIN symbols y ON y.file_id = s.id LEFT JOIN symbols p ON p.id = y.parent_id
                WHERE coalesce(p.kind, '') NOT IN ('fn', 'method')
             UNION
             SELECT s.path, s.id, t.name, t.name FROM scripts s JOIN types t ON t.file_id = s.id
             UNION
             SELECT f.path, f.id, substr(t.name, 9), t.name FROM types t
                JOIN files f ON f.id = t.file_id
                WHERE t.name >= 'window::' AND t.name < 'window:;'
                  AND f.language IN ('javascript', 'typescript')
             ORDER BY 1, 3, 4",
        )?;
        let mut globals: HashMap<String, Vec<(i64, String)>> = HashMap::new();
        let mut rows = stmt.query([])?;
        while let Some(row) = rows.next()? {
            let name = row.get_ref(2)?.as_str()?;
            let is_name = name
                .chars()
                .all(|c| c.is_alphanumeric() || matches!(c, '_' | '$'));
            if is_name {
                let places = globals.entry(name.to_string()).or_default();
                let place: (i64, String) = (row.get(1)?, row.get(3)?);
                if !places.iter().any(|(file, _)| *file == place.0) {
                    places.push(place);
                }
            }
        }
        Ok(self.js.globals.get_or_init(|| globals))
    }

    /// True when a class derived from the one of `owner` defines this method again.
    fn is_js_overridden(&self, owner: &Value, member: &str) -> Result<bool> {
        let Value::Decl { file, path, .. } = owner else {
            return Ok(false);
        };
        if member.starts_with('#') {
            return Ok(false);
        }
        let derived = self.js_derived()?;
        let mut pending = vec![(*file, path.to_string())];
        let mut seen: HashSet<Path> = HashSet::new();
        while let Some(class) = pending.pop() {
            for other in derived.get(&class).into_iter().flatten() {
                if seen.insert(other.clone()) {
                    if !self
                        .js_symbols(other.0, &join(&other.1, member))?
                        .is_empty()
                    {
                        return Ok(true);
                    }
                    pending.push(other.clone());
                }
            }
        }
        Ok(false)
    }

    fn js_derived(&self) -> Result<&HashMap<Path, Vec<Path>>> {
        if let Some(derived) = self.js.derived.get() {
            return Ok(derived);
        }
        let classes: Vec<Path> = {
            let mut stmt = self.conn.prepare(
                "SELECT t.file_id, t.name FROM types t JOIN files f ON f.id = t.file_id
                 WHERE t.name LIKE '%::^' AND f.language IN ('javascript', 'typescript')
                 ORDER BY f.path, t.name",
            )?;
            stmt.query_map([], |r| Ok((r.get(0)?, r.get(1)?)))?
                .collect::<rusqlite::Result<_>>()?
        };
        let mut derived: HashMap<Path, Vec<Path>> = HashMap::new();
        for (file, fact) in classes {
            let class = fact.trim_end_matches("::^");
            let is_class = self
                .js_symbols(file, class)?
                .iter()
                .any(|symbol| symbol.kind == "class");
            if !is_class {
                continue;
            }
            let bases = self.js_fact(file, &fact, NO_PARAMS, false)?;
            let bases = match bases {
                Some(Value::Many { of, .. }) => of.to_vec(),
                Some(base) => vec![base],
                None => Vec::new(),
            };
            for base in bases {
                if let Value::Decl { file: of, path, .. } = base {
                    let key = (of, path.to_string());
                    let derived = derived.entry(key).or_default();
                    derived.push((file, class.to_string()));
                }
            }
        }
        Ok(self.js.derived.get_or_init(|| derived))
    }
}

/// `forEach` and `0.1` for `forEach#0.1`; nothing for the private member `#run`.
fn split_param(name: &str) -> Option<(&str, &str)> {
    let (function, place) = name.rsplit_once('#')?;
    let is_place = place.starts_with(|c: char| c.is_ascii_digit());
    (!function.is_empty() && is_place).then_some((function, place))
}

/// `run@12`: a function declared in another one.
fn is_local(path: &str) -> bool {
    path.rsplit("::")
        .next()
        .is_some_and(|name| name.contains('@'))
}

/// `@scope/name`, unlike `@/name`.
fn is_package_name(name: &str) -> bool {
    name.starts_with('@') && !name.starts_with("@/")
}

fn join_path(dir: &str, path: &str) -> String {
    if dir.is_empty() {
        path.to_string()
    } else {
        format!("{dir}/{path}")
    }
}
