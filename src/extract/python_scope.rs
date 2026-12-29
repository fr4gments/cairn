//! What each name of a Python file refers to, scope by scope. Lets the extractor tell
//! `np.add.at()` (an import) from `motion.at()` (some object).

use std::collections::HashMap;

use tree_sitter::Node;

use crate::extract::MAX_NAME_CHARS;
use crate::extract::python::{MAX_AST_DEPTH, is_constant_name};

/// Receiver of a call made on an object whose type is unknown.
pub const UNKNOWN_RECEIVER: &str = "?";
/// Longest list of alternatives kept for one name (`try: import a as x` / `except: import b as x`).
const MAX_IMPORTS_PER_NAME: usize = 4;

/// Everything one scope binds to a name. All fields empty: a plain variable or parameter.
#[derive(Default)]
struct Binding {
    /// Dotted import paths: `numpy`, `pkg.motion.Motion`, `.motion`.
    imports: Vec<String>,
    class: bool,
    function: bool,
    /// `global` / `nonlocal`: the name belongs to an enclosing scope.
    outer: bool,
}

#[derive(Default)]
struct Scope {
    parent: Option<usize>,
    names: HashMap<String, Binding>,
}

/// What a name used in a call stands for.
enum Meaning {
    /// Dotted import paths, `builtins.compile` for a name that Python itself provides.
    Imported(Vec<String>),
    Class,
    /// A function or constant of the file, or a name of a class body.
    Defined,
    /// A parameter or variable: it can hold anything.
    Variable,
}

/// Scope 0 is the module; the others are functions. Class bodies are left out: methods do not
/// see the names bound there.
pub struct Scopes {
    list: Vec<Scope>,
    by_function: HashMap<usize, usize>,
    /// Modules of `from module import *`.
    stars: Vec<String>,
}

impl Scopes {
    pub fn collect(root: Node, source: &str) -> Self {
        let mut scopes = Self {
            list: vec![Scope::default()],
            by_function: HashMap::new(),
            stars: Vec::new(),
        };
        // One entry per level of the tree: scope, and whether it is directly inside a class body.
        let mut levels = vec![(0usize, false)];
        let mut tree = root.walk();
        while let Some(&(scope, in_class)) = levels.last() {
            let node = tree.node();
            let mut child_in_class = in_class;
            let mut child_scope = scope;
            let mut descend = levels.len() <= MAX_AST_DEPTH;
            match node.kind() {
                "function_definition" => {
                    if !in_class && let Some(name) = field_text(node, "name", source) {
                        scopes.binding(scope, name).function = true;
                    }
                    child_scope = scopes.list.len();
                    child_in_class = false;
                    scopes.list.push(Scope {
                        parent: Some(scope),
                        names: HashMap::new(),
                    });
                    scopes.by_function.insert(node.id(), child_scope);
                    if let Some(params) = node.child_by_field_name("parameters") {
                        scopes.bind_parameters(child_scope, params, source);
                    }
                }
                "class_definition" => {
                    if !in_class && let Some(name) = field_text(node, "name", source) {
                        scopes.binding(scope, name).class = true;
                    }
                    child_in_class = true;
                }
                "import_statement" | "import_from_statement" => {
                    if !in_class {
                        scopes.bind_imports(scope, node, source);
                    }
                    descend = false;
                }
                "global_statement" | "nonlocal_statement" => {
                    let mut cursor = node.walk();
                    for name in node.named_children(&mut cursor) {
                        if let Some(name) = text(name, source) {
                            scopes.binding(scope, name).outer = true;
                            if node.kind() == "global_statement" {
                                scopes.binding(0, name);
                            }
                        }
                    }
                    descend = false;
                }
                "lambda" => {
                    if let Some(params) = node.child_by_field_name("parameters") {
                        scopes.bind_parameters(scope, params, source);
                    }
                }
                "assignment" | "for_statement" | "for_in_clause" if !in_class => {
                    if let Some(left) = node.child_by_field_name("left") {
                        scopes.bind_targets(scope, left, source);
                    }
                }
                "named_expression" if !in_class => {
                    if let Some(name) = node.child_by_field_name("name") {
                        scopes.bind_targets(scope, name, source);
                    }
                }
                "as_pattern_target" if !in_class => scopes.bind_targets(scope, node, source),
                // `case handler:` and `case Move(at):` bind `handler` and `at`.
                "case_pattern" => {
                    if let Some(name) = node.named_child(0).and_then(|n| text(n, source))
                        && node.named_child(0).is_some_and(|n| n.kind() == "dotted_name")
                    {
                        scopes.binding(scope, name);
                    }
                }
                _ => {}
            }
            // Source order, so that `global x` is seen before `x = ...`.
            if descend && tree.goto_first_child() {
                levels.push((child_scope, child_in_class));
                continue;
            }
            while !tree.goto_next_sibling() {
                levels.pop();
                if !tree.goto_parent() {
                    return scopes;
                }
            }
        }
        scopes
    }

    /// Scope of a `function_definition` node, or `current` when it was not collected.
    pub fn of_function(&self, function: Node, current: usize) -> usize {
        self.by_function.get(&function.id()).copied().unwrap_or(current)
    }

    /// Callee name and receiver of a bare call: `plus()` after `from numpy import add as plus`
    /// is `add` in `numpy`. `in_class_body`: the call is directly in a class body.
    pub fn bare_call(&self, scope: usize, name: &str, in_class_body: bool) -> (String, Option<String>) {
        match self.meaning(scope, name, in_class_body) {
            Meaning::Imported(paths) => match split_imports(&paths) {
                Some((target, modules)) => (target, Some(modules)),
                None => (name.to_string(), None),
            },
            Meaning::Class | Meaning::Defined => (name.to_string(), None),
            Meaning::Variable => (name.to_string(), Some(UNKNOWN_RECEIVER.to_string())),
        }
    }

    /// Receiver of `object.method()`, in the format of `ExtractedEdge::receiver`.
    pub fn receiver(&self, scope: usize, object: Node, source: &str, in_class_body: bool) -> String {
        let mut attrs: Vec<&str> = Vec::new();
        let mut len = 0usize;
        let mut root = object;
        while root.kind() == "attribute" {
            let (Some(attr), Some(inner)) = (
                field_text(root, "attribute", source),
                root.child_by_field_name("object"),
            ) else {
                return UNKNOWN_RECEIVER.to_string();
            };
            len += attr.len() + 1;
            if len > MAX_NAME_CHARS {
                return UNKNOWN_RECEIVER.to_string();
            }
            attrs.push(attr);
            root = inner;
        }
        if root.kind() == "identifier"
            && let Some(name) = text(root, source)
            && name.len() <= MAX_NAME_CHARS
        {
            match self.meaning(scope, name, in_class_body) {
                Meaning::Imported(paths) => {
                    attrs.reverse();
                    let attrs = attrs.join(".");
                    let paths: Vec<String> =
                        paths.iter().map(|path| join_import(path, &attrs)).collect();
                    return paths.join("|");
                }
                Meaning::Class if attrs.is_empty() => return format!("@{name}"),
                _ => {}
            }
        }
        UNKNOWN_RECEIVER.to_string()
    }

    fn meaning(&self, scope: usize, name: &str, in_class_body: bool) -> Meaning {
        let Some((found_in, binding)) = self.lookup(scope, name) else {
            // Class bodies are not collected: the name may be bound there.
            if in_class_body {
                return Meaning::Defined;
            }
            if self.stars.is_empty() {
                return Meaning::Imported(vec![format!("builtins.{name}")]);
            }
            if self.stars.len() > MAX_IMPORTS_PER_NAME {
                return Meaning::Variable;
            }
            let paths = self.stars.iter().map(|module| join_import(module, name));
            return Meaning::Imported(paths.collect());
        };
        if binding.class && binding.imports.is_empty() && !binding.function {
            Meaning::Class
        } else if binding.class || binding.function {
            // `try: from math import cbrt` / `except ImportError: def cbrt()`: the local one.
            Meaning::Defined
        } else if !binding.imports.is_empty() {
            Meaning::Imported(binding.imports.clone())
        } else if found_in == 0 && is_constant_name(name) {
            Meaning::Defined
        } else {
            Meaning::Variable
        }
    }

    /// Closest binding of `name`, with the scope it was found in.
    fn lookup(&self, mut scope: usize, name: &str) -> Option<(usize, &Binding)> {
        loop {
            let current = &self.list[scope];
            if let Some(binding) = current.names.get(name)
                && (!binding.outer || !binding.imports.is_empty())
            {
                return Some((scope, binding));
            }
            scope = current.parent?;
        }
    }

    fn binding(&mut self, scope: usize, name: &str) -> &mut Binding {
        self.list[scope].names.entry(name.to_string()).or_default()
    }

    fn bind_import(&mut self, scope: usize, name: &str, path: String) {
        // A path this long cannot be a real module: leave the name as a plain variable.
        let fits = path.len() <= MAX_NAME_CHARS;
        let binding = self.binding(scope, name);
        if fits && binding.imports.len() < MAX_IMPORTS_PER_NAME && !binding.imports.contains(&path) {
            binding.imports.push(path.clone());
        }
        // `global np` then `import numpy as np` in a function: every function sees it.
        if binding.outer && scope != 0 {
            self.bind_import(0, name, path);
        }
    }

    fn bind_imports(&mut self, scope: usize, node: Node, source: &str) {
        let module: Option<String> = field_text(node, "module_name", source)
            .map(|m| m.chars().filter(|c| !c.is_whitespace()).collect());
        let mut cursor = node.walk();
        if let Some(module) = &module
            && node.named_children(&mut cursor).any(|c| c.kind() == "wildcard_import")
        {
            // A path this long cannot be a real module.
            if module.len() <= MAX_NAME_CHARS
                && self.stars.len() <= MAX_IMPORTS_PER_NAME
                && !self.stars.contains(module)
            {
                self.stars.push(module.clone());
            }
            return;
        }
        for item in node.children_by_field_name("name", &mut cursor) {
            let (path, alias) = if item.kind() == "aliased_import" {
                (field_text(item, "name", source), field_text(item, "alias", source))
            } else {
                (text(item, source), None)
            };
            let Some(path) = path else { continue };
            match (&module, alias) {
                (Some(module), alias) => {
                    self.bind_import(scope, alias.unwrap_or(path), join_import(module, path));
                }
                (None, Some(alias)) => self.bind_import(scope, alias, path.to_string()),
                // `import os.path` binds `os`.
                (None, None) => {
                    let top = path.split('.').next().unwrap_or(path);
                    self.bind_import(scope, top, top.to_string());
                }
            }
        }
    }

    fn bind_parameters(&mut self, scope: usize, params: Node, source: &str) {
        let mut cursor = params.walk();
        for param in params.named_children(&mut cursor) {
            let target = match param.kind() {
                "default_parameter" | "typed_default_parameter" => param.child_by_field_name("name"),
                "typed_parameter" => param.named_child(0),
                _ => Some(param),
            };
            if let Some(target) = target {
                self.bind_targets(scope, target, source);
            }
        }
    }

    /// Binds the names of an assignment target. `self.x = ...` and `a[i] = ...` bind nothing.
    fn bind_targets(&mut self, scope: usize, target: Node, source: &str) {
        let mut stack = vec![target];
        while let Some(node) = stack.pop() {
            match node.kind() {
                "identifier" => {
                    if let Some(name) = text(node, source) {
                        self.binding(scope, name);
                    }
                }
                "pattern_list" | "tuple_pattern" | "list_pattern" | "list_splat_pattern"
                | "dictionary_splat_pattern" | "as_pattern_target" | "tuple" | "list" => {
                    let mut cursor = node.walk();
                    stack.extend(node.named_children(&mut cursor));
                }
                _ => {}
            }
        }
    }
}

/// Splits `numpy.add` into the callee `add` and the module `numpy`. Several paths give their
/// modules separated by `|`, provided that they all end with the same name.
fn split_imports(paths: &[String]) -> Option<(String, String)> {
    let mut target: Option<&str> = None;
    let mut modules: Vec<&str> = Vec::new();
    for path in paths {
        let dot = path.rfind('.')?;
        let (module, last) = (&path[..dot], &path[dot + 1..]);
        // `.motion` is `motion` in the package `.`: the leading dots belong to the module.
        let module = if module.is_empty() || module.ends_with('.') {
            &path[..=dot]
        } else {
            module
        };
        if *target.get_or_insert(last) != last {
            return None;
        }
        modules.push(module);
    }
    Some((target?.to_string(), modules.join("|")))
}

/// `numpy` + `add` is `numpy.add`, `.` + `motion` is `.motion`.
fn join_import(path: &str, attrs: &str) -> String {
    if attrs.is_empty() {
        path.to_string()
    } else if path.ends_with('.') {
        format!("{path}{attrs}")
    } else {
        format!("{path}.{attrs}")
    }
}

fn text<'a>(node: Node, source: &'a str) -> Option<&'a str> {
    source.get(node.start_byte()..node.end_byte())
}

fn field_text<'a>(node: Node, field: &str, source: &'a str) -> Option<&'a str> {
    text(node.child_by_field_name(field)?, source)
}
