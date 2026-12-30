//! What each name of a C++ function refers to, to tell `motion.at()` from `vector.at()`.
//!
//! Only the variables of the functions are followed here. Everything else (members, globals,
//! types...) may be declared in another file: the name is kept, with the scope in which it was
//! read, and `receivers/cpp.rs` looks for it.

use std::cell::Cell;
use std::collections::HashMap;
use std::rc::Rc;

use tree_sitter::Node;

use super::cpp::{extract_declarator_name, inner_declarator, strip_template_args};
use super::receiver::{Decls, join};

/// Longest description kept for a receiver or a type.
const MAX_TYPE_CHARS: usize = 240;
/// Nodes examined to understand one expression.
const EVAL_BUDGET: u32 = 96;
/// Something that no method of the repository is called on: a number, a lambda...
pub const PLAIN: &str = "%std::primitive";

/// Type of an expression: a path (see `type_expr`), and how many times it is pointed to.
#[derive(Debug, Clone, PartialEq)]
struct Ty {
    pointers: usize,
    /// Empty when nothing is known.
    path: String,
}

impl Ty {
    const UNKNOWN: Self = Self {
        pointers: 0,
        path: String::new(),
    };

    fn plain() -> Self {
        Self::of(PLAIN.to_string())
    }

    fn of(path: String) -> Self {
        Self { pointers: 0, path }
    }

    fn is_unknown(&self) -> bool {
        self.path.is_empty()
    }

    fn pointed(mut self, times: usize) -> Self {
        self.pointers += times;
        self
    }

    /// `~` for `->`, `*`, `[]`, `#0` for the first part, a member, or `name()` for a call.
    fn then(self, step: &str) -> Self {
        if self.is_unknown() {
            return self;
        }
        match (step, self.pointers) {
            ("~" | "*" | "[]", 1..) => Self {
                pointers: self.pointers - 1,
                path: self.path,
            },
            // The elements of an array.
            ("begin()", 1..) => self,
            (_, 0) => Self::of(format!("{}::{step}", self.path)),
            _ => Self::UNKNOWN,
        }
    }

    fn describe(&self) -> Option<String> {
        let is_short = self.pointers + self.path.len() <= MAX_TYPE_CHARS;
        (is_short && !self.is_unknown()).then(|| "&".repeat(self.pointers) + &self.path)
    }

    fn receiver(&self) -> String {
        self.describe().unwrap_or_else(|| "?".to_string())
    }
}

enum Def<'t> {
    /// Type and declarator of a variable, its initial value, and the steps from it to the
    /// variable.
    Variable(
        Option<Node<'t>>,
        Option<Node<'t>>,
        Option<Node<'t>>,
        Vec<String>,
    ),
    /// `using W = Motion;` in a function.
    Alias(Node<'t>, Option<Node<'t>>),
    /// `using x::Motion;` in a function.
    Using(String),
    /// `$T0`: parameter of a class template, `$F0`: of a function template.
    TypeParam(String),
    Opaque,
}

pub struct CppScopes<'t, 's> {
    source: &'s str,
    /// Something in the file could not be read, often because of a macro.
    has_errors: bool,
    decls: Decls<Def<'t>>,
    facts: Vec<Fact<'t>>,
    /// See `ExtractedFile::types`.
    pub types: Vec<(String, String)>,
}

struct Fact<'t> {
    name: String,
    /// Scope in which the type was written.
    scope: Rc<str>,
    source: Source<'t>,
}

enum Source<'t> {
    Declared(Node<'t>, Option<Node<'t>>),
    Value(Node<'t>),
    /// Already described. After `=`, another name of the same thing.
    Text(String),
    /// Base classes.
    Bases(Node<'t>),
}

#[derive(Clone)]
struct Place {
    /// Namespaces and classes around the node.
    scope: Rc<str>,
    /// The innermost namespace.
    namespace: Rc<str>,
    in_class: bool,
    in_function: bool,
    /// In a namespace without a name: nothing there can be used by another file.
    is_private: bool,
    /// In a class that a macro hides: `class API Motion : Base { ... }` is read as a function.
    is_hidden: bool,
    /// End of the enclosing block, in a function.
    block_end: usize,
    /// Parameters of the class templates around the node.
    class_params: Rc<[String]>,
    /// Parameters of the `template <...>` just before the node, and where it starts.
    template: Option<(Rc<[String]>, usize)>,
}

impl<'t, 's> CppScopes<'t, 's> {
    pub fn collect(root: Node<'t>, source: &'s str) -> Self {
        let mut scopes = Self {
            source,
            has_errors: root.has_error(),
            decls: Decls::new(),
            facts: Vec::new(),
            types: Vec::new(),
        };
        let mut levels = vec![Place {
            scope: Rc::from(""),
            namespace: Rc::from(""),
            in_class: false,
            in_function: false,
            is_private: false,
            is_hidden: false,
            block_end: source.len() + 1,
            class_params: Rc::from([]),
            template: None,
        }];
        let mut tree = root.walk();
        while let Some(place) = levels.last() {
            let node = tree.node();
            // Most nodes are leaves, that declare nothing.
            let inner = if node.child_count() == 0 {
                place.clone()
            } else {
                scopes.enter(node, &place.clone())
            };
            if tree.goto_first_child() {
                levels.push(inner);
                continue;
            }
            while !tree.goto_next_sibling() {
                levels.pop();
                if !tree.goto_parent() {
                    levels.clear();
                    break;
                }
            }
        }
        scopes.decls.sort();
        scopes.describe_types();
        scopes
    }

    /// Records what a node declares, and gives the place of its children.
    fn enter(&mut self, node: Node<'t>, place: &Place) -> Place {
        let mut inner = place.clone();
        inner.template = None;
        match node.kind() {
            "template_declaration" => {
                inner.template = self.add_template_params(node, place);
            }
            "namespace_definition" => {
                if let Some(name) = self.field(node, "name") {
                    inner.scope = Rc::from(join(&place.scope, name.trim_start_matches("::")));
                    inner.namespace = Rc::clone(&inner.scope);
                } else {
                    inner.is_private = true;
                }
            }
            "class_specifier" | "struct_specifier" | "union_specifier" => {
                self.enter_class(node, place, &mut inner);
            }
            // `MACRO namespace a { ... }`, read as a function named `namespace`.
            "function_definition" if self.is_namespace(node) => {}
            "function_definition" => {
                let declarator = node.child_by_field_name("declarator");
                self.add_function(node, declarator, place);
                self.add_parameters(node, declarator);
                if let Some((_, Some(owner))) =
                    declarator.and_then(|d| extract_declarator_name(d, self.source))
                {
                    let owner = strip_template_args(&owner);
                    inner.scope = Rc::from(join(&place.scope, owner.trim_start_matches("::")));
                }
                inner.in_function = true;
                inner.in_class = false;
                inner.is_hidden = declarator.is_some_and(|d| d.kind() == "identifier");
                inner.block_end = node.end_byte();
            }
            "lambda_expression" => {
                self.add_parameters(node, node.child_by_field_name("declarator"));
                if let Some(captures) = node.child_by_field_name("captures") {
                    let mut cursor = captures.walk();
                    for capture in captures.named_children(&mut cursor) {
                        if let (Some(name), Some(value)) = (
                            self.field(capture, "left"),
                            capture.child_by_field_name("right"),
                        ) {
                            let def = Def::Variable(None, None, Some(value), Vec::new());
                            self.decls
                                .add(name, captures.end_byte(), node.end_byte(), def);
                        }
                    }
                }
                inner.in_function = true;
                inner.in_class = false;
                inner.is_hidden = false;
                inner.block_end = node.end_byte();
            }
            "compound_statement" | "for_statement" | "if_statement" | "while_statement"
            | "switch_statement" | "do_statement" => inner.block_end = node.end_byte(),
            "for_range_loop" => {
                inner.block_end = node.end_byte();
                if let (Some(ty), Some(declarator), Some(right), Some(body)) = (
                    node.child_by_field_name("type"),
                    node.child_by_field_name("declarator"),
                    node.child_by_field_name("right"),
                    node.child_by_field_name("body"),
                ) {
                    let steps = ["begin()", "*"].map(str::to_string).to_vec();
                    self.add_variable(
                        ty,
                        declarator,
                        Some(right),
                        steps,
                        body.start_byte(),
                        &inner,
                    );
                }
            }
            "catch_clause" => {
                if let Some(params) = node.child_by_field_name("parameters") {
                    self.add_parameter_list(params, node.start_byte(), node.end_byte());
                }
            }
            "declaration" => {
                if place.in_function {
                    self.hide(node, "declarator", place);
                    self.add_local_declaration(node, place);
                } else {
                    self.add_member_or_global(node, place);
                }
            }
            "field_declaration" if !place.in_function => self.add_member_or_global(node, place),
            "alias_declaration" => {
                if let (Some(name), Some(ty)) =
                    (self.field(node, "name"), node.child_by_field_name("type"))
                {
                    if place.in_function {
                        self.hide(node, "name", place);
                        let def = Def::Alias(ty, None);
                        self.decls.add(name, node.end_byte(), place.block_end, def);
                    } else {
                        self.add_fact(join(&place.scope, name), place, Source::Declared(ty, None));
                    }
                }
            }
            "type_definition" => {
                let Some(ty) = node.child_by_field_name("type") else {
                    return inner;
                };
                let mut cursor = node.walk();
                for declarator in node.children_by_field_name("declarator", &mut cursor) {
                    let Some((name, _)) = extract_declarator_name(declarator, self.source) else {
                        continue;
                    };
                    if place.in_function {
                        let def = Def::Alias(ty, Some(declarator));
                        self.decls.add(&name, node.end_byte(), place.block_end, def);
                    } else if self.field(ty, "name") != Some(name.as_str()) {
                        let source = Source::Declared(ty, Some(declarator));
                        self.add_fact(join(&place.scope, &name), place, source);
                    }
                }
            }
            "using_declaration" => self.add_using(node, place),
            "preproc_include" => {
                let path = self.field(node, "path").unwrap_or("").trim_matches('"');
                let name = path.rsplit(['/', '\\']).next().unwrap_or(path);
                if is_source_file(name) {
                    self.add_fact("+".to_string(), place, Source::Text(name.to_string()));
                }
            }
            "namespace_alias_definition" => {
                let mut cursor = node.walk();
                let target = node
                    .named_children(&mut cursor)
                    .last()
                    .and_then(|n| self.text(n));
                if let (Some(name), Some(target)) = (self.field(node, "name"), target) {
                    let target = target.split_whitespace().collect::<String>();
                    if place.in_function {
                        let def = Def::Using(target);
                        self.decls.add(name, node.end_byte(), place.block_end, def);
                    } else {
                        let path = format!("={}", scoped(&place.scope, &target));
                        self.add_fact(join(&place.scope, name), place, Source::Text(path));
                    }
                }
            }
            _ => {}
        }
        inner
    }

    /// `namespace a` just before the body of a function that has no parameters.
    fn is_namespace(&self, function: Node) -> bool {
        let (Some(declarator), Some(body)) = (
            function.child_by_field_name("declarator"),
            function.child_by_field_name("body"),
        ) else {
            return false;
        };
        if is_function(declarator) {
            return false;
        }
        let header = &self.source[function.start_byte()..body.start_byte()];
        let mut words = header.split_whitespace().rev();
        words.next() == Some("namespace") || words.next() == Some("namespace")
    }

    /// The members of a hidden class have a name, but nobody knows of which class.
    fn hide(&mut self, node: Node<'t>, field: &str, place: &Place) {
        if !place.is_hidden {
            return;
        }
        let mut cursor = node.walk();
        for name in node.children_by_field_name(field, &mut cursor) {
            let name = match name.kind() {
                "init_declarator" => name.child_by_field_name("declarator").unwrap_or(name),
                _ => name,
            };
            if let Some((name, _)) = extract_declarator_name(name, self.source) {
                self.add_fact(name, place, Source::Text("?".to_string()));
            }
        }
    }

    fn enter_class(&mut self, node: Node<'t>, place: &Place, inner: &mut Place) {
        let Some(body) = node.child_by_field_name("body") else {
            return;
        };
        let name = node.child_by_field_name("name");
        // `template <> struct Pool<int>`: its members are not those of the other pools.
        let is_special = name.is_some_and(|n| n.kind() == "template_type");
        inner.in_class = true;
        inner.in_function = place.in_function || is_special;
        if is_special && let Some(name) = name.and_then(|n| self.text(n)) {
            let name = join(&place.scope, &strip_template_args(name));
            self.add_fact(join(&name, "<>"), place, Source::Text("?".to_string()));
        }
        let Some(name) = name.and_then(|n| self.text(n)).filter(|_| !is_special) else {
            // The members of an anonymous `union` are those of the class around it. Those of a
            // `struct { ... } name;` cannot be reached.
            let has_name = node
                .parent()
                .is_some_and(|p| p.child_by_field_name("declarator").is_some());
            inner.in_function |= has_name;
            return;
        };
        let name = join(&place.scope, &strip_template_args(name));
        inner.scope = Rc::from(name.as_str());
        let own: Rc<[String]> = place
            .template
            .as_ref()
            .map_or_else(|| Rc::from([]), |(params, _)| Rc::clone(params));
        // `T` of the class around is not one of the parameters of this class.
        for param in place.class_params.iter().filter(|p| !own.contains(p)) {
            self.decls
                .add(param, body.start_byte(), body.end_byte(), Def::Opaque);
        }
        inner.class_params = own;
        if place.in_function {
            return;
        }
        let mut cursor = node.walk();
        if let Some(bases) = node
            .named_children(&mut cursor)
            .find(|c| c.kind() == "base_class_clause")
        {
            // Written where the class is, but `T` is one of its own parameters.
            self.add_fact(join(&name, "^"), place, Source::Bases(bases));
        }
    }

    fn text(&self, node: Node) -> Option<&'s str> {
        node.utf8_text(self.source.as_bytes()).ok().map(str::trim)
    }

    fn field(&self, node: Node, name: &str) -> Option<&'s str> {
        self.text(node.child_by_field_name(name)?)
            .filter(|text| !text.is_empty())
    }

    fn add_fact(&mut self, name: String, place: &Place, source: Source<'t>) {
        self.facts.push(Fact {
            name,
            scope: Rc::clone(&place.scope),
            source,
        });
    }

    fn add_template_params(
        &mut self,
        node: Node<'t>,
        place: &Place,
    ) -> Option<(Rc<[String]>, usize)> {
        let params = node.child_by_field_name("parameters")?;
        let mut cursor = node.walk();
        let declared = node.named_children(&mut cursor).last()?;
        let kind = match declared.kind() {
            "class_specifier" | "struct_specifier" | "union_specifier" | "alias_declaration" => 'T',
            _ => 'F',
        };
        let mut names = Vec::new();
        let mut cursor = params.walk();
        for (i, param) in params
            .named_children(&mut cursor)
            .filter(|p| p.kind() != "comment")
            .enumerate()
        {
            let is_type = param.kind().contains("type_parameter_declaration");
            let mut cursor = param.walk();
            let name = match param.child_by_field_name("name") {
                Some(name) => self.text(name),
                None if is_type => param
                    .named_children(&mut cursor)
                    .find(|c| c.kind() == "type_identifier")
                    .and_then(|n| self.text(n)),
                // `int N`, `Concept T`
                None => param
                    .child_by_field_name("declarator")
                    .and_then(|d| self.text(d)),
            };
            let Some(name) = name else {
                names.push(String::new());
                continue;
            };
            let is_pack = param.kind().starts_with("variadic");
            let def = if is_pack || kind == 'F' && place.in_function {
                Def::Opaque
            } else {
                Def::TypeParam(format!("${kind}{i}"))
            };
            self.decls
                .add(name, node.start_byte(), node.end_byte(), def);
            if self.has_errors {
                // The class may end after its `template`.
                self.decls.add(name, 0, self.source.len(), Def::Opaque);
            }
            names.push(name.to_string());
        }
        Some((Rc::from(names), node.start_byte()))
    }

    /// Type returned by a function, of a class or not.
    fn add_function(&mut self, node: Node<'t>, declarator: Option<Node<'t>>, place: &Place) {
        let (Some(ty), Some(declarator)) = (node.child_by_field_name("type"), declarator) else {
            return;
        };
        if place.in_function {
            return;
        }
        let Some((name, owner)) = extract_declarator_name(declarator, self.source) else {
            return;
        };
        // `Motion::at` is described in the class.
        if owner.is_none_or(|owner| owner.is_empty()) {
            let name: String = name.split_whitespace().collect();
            if place.in_class
                && node
                    .parent()
                    .is_some_and(|p| p.kind() == "friend_declaration")
            {
                // Function of the namespace, although it is written in the class.
                let path = format!("=@{}/{name}", place.scope);
                self.add_fact(join(&place.namespace, &name), place, Source::Text(path));
            }
            let name = join(&place.scope, &name);
            if !place.in_class && (place.is_private || self.is_static(node)) {
                self.add_fact(join(&name, "!"), place, Source::Text("?".to_string()));
            }
            self.add_fact(name + "()", place, Source::Declared(ty, Some(declarator)));
        }
    }

    fn is_static(&self, node: Node) -> bool {
        let mut cursor = node.walk();
        node.children(&mut cursor)
            .any(|c| c.kind() == "storage_class_specifier" && self.text(c) == Some("static"))
    }

    /// `declaration` and `field_declaration` outside of the functions.
    fn add_member_or_global(&mut self, node: Node<'t>, place: &Place) {
        let Some(ty) = node.child_by_field_name("type") else {
            return;
        };
        let mut cursor = node.walk();
        for declarator in node.children_by_field_name("declarator", &mut cursor) {
            if is_function(declarator) {
                self.add_function(node, Some(declarator), place);
                continue;
            }
            let (target, value) = match declarator.kind() {
                "init_declarator" => (
                    declarator.child_by_field_name("declarator"),
                    declarator.child_by_field_name("value"),
                ),
                _ => (Some(declarator), None),
            };
            let Some(target) = target else { continue };
            let Some((name, owner)) = extract_declarator_name(target, self.source) else {
                continue;
            };
            if owner.is_some_and(|owner| !owner.is_empty()) {
                continue;
            }
            let source = match value.filter(|_| is_auto(ty)) {
                Some(value) => Source::Value(value),
                None => Source::Declared(ty, Some(target)),
            };
            self.add_fact(join(&place.scope, &name), place, source);
        }
    }

    fn add_local_declaration(&mut self, node: Node<'t>, place: &Place) {
        let Some(ty) = node.child_by_field_name("type") else {
            return;
        };
        let mut cursor = node.walk();
        for declarator in node.children_by_field_name("declarator", &mut cursor) {
            let (target, value) = match declarator.kind() {
                "init_declarator" => (
                    declarator.child_by_field_name("declarator"),
                    declarator.child_by_field_name("value"),
                ),
                // `if (auto x = f())`
                _ => (Some(declarator), node.child_by_field_name("value")),
            };
            if let Some(target) = target {
                self.add_variable(ty, target, value, Vec::new(), declarator.end_byte(), place);
            }
        }
    }

    fn add_variable(
        &mut self,
        ty: Node<'t>,
        declarator: Node<'t>,
        value: Option<Node<'t>>,
        steps: Vec<String>,
        from: usize,
        place: &Place,
    ) {
        // `auto [a, b] = pair;`
        let bindings = match declarator.kind() {
            "structured_binding_declarator" => Some(declarator),
            "reference_declarator" => declarator
                .named_child(0)
                .filter(|c| c.kind() == "structured_binding_declarator"),
            _ => None,
        };
        if let Some(bindings) = bindings {
            let mut cursor = bindings.walk();
            for (i, name) in bindings.named_children(&mut cursor).enumerate() {
                if let Some(name) = self.text(name) {
                    let steps = steps.iter().cloned().chain([format!("#{i}")]).collect();
                    let def = Def::Variable(None, None, value, steps);
                    self.decls.add(name, from, place.block_end, def);
                }
            }
            return;
        }
        let Some((name, _)) = extract_declarator_name(declarator, self.source) else {
            return;
        };
        let def = if is_auto(ty) {
            Def::Variable(None, None, value, steps)
        } else {
            Def::Variable(Some(ty), Some(declarator), None, Vec::new())
        };
        self.decls.add(&name, from, place.block_end, def);
    }

    /// Parameters of a function or of a lambda, visible in all of it.
    fn add_parameters(&mut self, function: Node<'t>, declarator: Option<Node<'t>>) {
        let mut node = declarator;
        for _ in 0..32 {
            let Some(declarator) = node else { return };
            if let Some(params) = declarator.child_by_field_name("parameters") {
                self.add_parameter_list(params, function.start_byte(), function.end_byte());
                return;
            }
            node = inner_declarator(declarator);
        }
    }

    fn add_parameter_list(&mut self, params: Node<'t>, from: usize, to: usize) {
        let mut cursor = params.walk();
        for param in params.named_children(&mut cursor) {
            let Some(declarator) = param.child_by_field_name("declarator") else {
                continue;
            };
            let Some((name, _)) = extract_declarator_name(declarator, self.source) else {
                continue;
            };
            let def = match param.child_by_field_name("type") {
                Some(ty) if !is_auto(ty) && param.kind() != "variadic_parameter_declaration" => {
                    Def::Variable(Some(ty), Some(declarator), None, Vec::new())
                }
                _ => Def::Opaque,
            };
            self.decls.add(&name, from, to, def);
        }
    }

    /// `using namespace a;`, or `using a::Motion;`.
    fn add_using(&mut self, node: Node<'t>, place: &Place) {
        let mut cursor = node.walk();
        let is_namespace = node
            .children(&mut cursor)
            .any(|child| child.kind() == "namespace");
        let Some(path) = node.named_child(0).and_then(|n| self.text(n)) else {
            return;
        };
        let path = strip_template_args(path);
        if is_namespace {
            let path = scoped(&place.scope, &path);
            self.add_fact("*".to_string(), place, Source::Text(path));
        } else if let Some((_, name)) = path.rsplit_once("::") {
            if place.in_function {
                let def = Def::Using(path.clone());
                self.decls.add(name, node.end_byte(), place.block_end, def);
            } else if !place.in_class {
                let text = format!("={}", scoped(&place.scope, &path));
                self.add_fact(join(&place.scope, name), place, Source::Text(text));
            }
        }
    }

    /// Fills `types`. A name described in several ways is unknown.
    fn describe_types(&mut self) {
        let mut found: HashMap<String, String> = HashMap::new();
        // `*`: namespaces that are used, `+`: source files that are included.
        let mut lists: HashMap<String, Vec<String>> = HashMap::new();
        for fact in std::mem::take(&mut self.facts) {
            let budget = Cell::new(EVAL_BUDGET);
            let scope = &fact.scope;
            let ty = match fact.source {
                Source::Declared(ty, declarator) => {
                    self.declared(ty, declarator, scope, &budget).describe()
                }
                Source::Value(value) => self.value(value, scope, &budget).describe(),
                Source::Text(text) if fact.name == "*" || fact.name == "+" => {
                    lists.entry(fact.name).or_default().push(text);
                    continue;
                }
                Source::Text(text) => Some(text),
                Source::Bases(bases) => Some(self.bases(bases, scope, &budget)),
            };
            let ty = ty.unwrap_or_else(|| "?".to_string());
            found
                .entry(fact.name)
                .and_modify(|other| {
                    if *other != ty {
                        *other = "?".to_string();
                    }
                })
                .or_insert(ty);
        }
        for (name, mut list) in lists {
            list.sort();
            list.dedup();
            found.insert(name, list.join("|"));
        }
        if self.has_errors {
            found.insert("!".to_string(), "?".to_string());
        }
        self.types = found.into_iter().collect();
        self.types.sort();
    }

    fn bases(&self, clause: Node<'t>, scope: &str, budget: &Cell<u32>) -> String {
        let mut cursor = clause.walk();
        let bases = clause
            .named_children(&mut cursor)
            .filter(|c| {
                matches!(
                    c.kind(),
                    "type_identifier" | "qualified_identifier" | "template_type"
                )
            })
            .map(|base| self.ty(base, scope, budget).receiver());
        bases.collect::<Vec<_>>().join("|")
    }

    /// Type of what is declared by `Motion *name[3]`, or returned by `Motion *name()`.
    fn declared(
        &self,
        ty: Node<'t>,
        declarator: Option<Node<'t>>,
        scope: &str,
        budget: &Cell<u32>,
    ) -> Ty {
        let mut pointers = 0;
        let mut node = declarator;
        while let Some(declarator) = node {
            match declarator.kind() {
                "pointer_declarator"
                | "abstract_pointer_declarator"
                | "array_declarator"
                | "abstract_array_declarator" => pointers += 1,
                "function_declarator" | "abstract_function_declarator" => {
                    if inner_declarator(declarator)
                        .is_some_and(|d| d.kind() == "parenthesized_declarator")
                    {
                        // Pointer to a function.
                        return Ty::plain();
                    }
                    let mut cursor = declarator.walk();
                    if let Some(returned) = declarator
                        .named_children(&mut cursor)
                        .find(|c| c.kind() == "trailing_return_type")
                        .and_then(|c| c.named_child(0))
                    {
                        return self.ty(returned, scope, budget);
                    }
                    break;
                }
                _ => {}
            }
            node = inner_declarator(declarator);
        }
        self.ty(ty, scope, budget).pointed(pointers)
    }

    /// A type, as it is written.
    fn ty(&self, node: Node<'t>, scope: &str, budget: &Cell<u32>) -> Ty {
        if !spend(budget) {
            return Ty::UNKNOWN;
        }
        match node.kind() {
            "primitive_type" | "sized_type_specifier" => Ty::plain(),
            "type_descriptor" => match node.child_by_field_name("type") {
                Some(ty) => {
                    self.declared(ty, node.child_by_field_name("declarator"), scope, budget)
                }
                None => Ty::UNKNOWN,
            },
            "type_identifier"
            | "identifier"
            | "namespace_identifier"
            | "qualified_identifier"
            | "template_type"
            | "template_function"
            | "nested_namespace_specifier" => self.path(node, scope, budget),
            // `struct ggml_tensor`, or the class itself in `struct A { ... } a;`
            "class_specifier" | "struct_specifier" | "union_specifier" => {
                match node.child_by_field_name("name") {
                    Some(name) => self.ty(name, scope, budget),
                    None => Ty::UNKNOWN,
                }
            }
            "enum_specifier" => Ty::plain(),
            // `typename T::value_type`
            "dependent_type" => match node.named_child(0) {
                Some(ty) => self.ty(ty, scope, budget),
                None => Ty::UNKNOWN,
            },
            "decltype" => match node.named_child(0) {
                Some(value) => self.value(value, scope, budget),
                None => Ty::UNKNOWN,
            },
            _ => Ty::UNKNOWN,
        }
    }

    /// `a::Pool<Motion>`, in a type or in an expression.
    fn path(&self, node: Node<'t>, scope: &str, budget: &Cell<u32>) -> Ty {
        let mut path: Option<Ty> = None;
        let mut is_absolute = false;
        let mut node = node;
        for depth in 0..32 {
            let (part, rest) = match node.kind() {
                "qualified_identifier" => (
                    node.child_by_field_name("scope"),
                    node.child_by_field_name("name"),
                ),
                _ => (Some(node), None),
            };
            is_absolute |= depth == 0 && part.is_none();
            if let Some(part) = part {
                let (name, args) = match part.kind() {
                    "template_type" | "template_function" => (
                        part.child_by_field_name("name"),
                        part.child_by_field_name("arguments"),
                    ),
                    "dependent_name" => (part.named_child(0), None),
                    "decltype" | "destructor_name" | "operator_name" | "operator_cast" => {
                        return Ty::UNKNOWN;
                    }
                    _ => (Some(part), None),
                };
                let Some(name) = name.and_then(|n| self.text(n)) else {
                    return Ty::UNKNOWN;
                };
                let args = args.map_or(String::new(), |args| self.arguments(args, scope, budget));
                path = Some(match path {
                    Some(path) => path.then(&format!("{name}{args}")),
                    None if is_absolute => Ty::of(format!("@{name}{args}")),
                    None => self.name(name, &args, node.start_byte(), scope, budget),
                });
            }
            match rest {
                Some(rest) => node = rest,
                None => break,
            }
        }
        path.unwrap_or(Ty::UNKNOWN)
    }

    /// `<Motion, 3>`
    fn arguments(&self, args: Node<'t>, scope: &str, budget: &Cell<u32>) -> String {
        let mut cursor = args.walk();
        let args: Vec<String> = args
            .named_children(&mut cursor)
            .filter(|c| c.kind() != "comment")
            .map(|arg| match arg.kind() {
                "type_descriptor" => self.ty(arg, scope, budget).receiver(),
                _ => PLAIN.to_string(),
            })
            .collect();
        format!("<{}>", args.join(","))
    }

    /// What a name alone means at `pos`.
    fn name(&self, name: &str, args: &str, pos: usize, scope: &str, budget: &Cell<u32>) -> Ty {
        match self.decls.get(name, pos) {
            _ if !spend(budget) => Ty::UNKNOWN,
            Some(Def::Variable(Some(ty), declarator, ..)) => {
                self.declared(*ty, *declarator, scope, budget)
            }
            Some(Def::Variable(None, _, Some(value), steps)) => {
                let base = self.value(*value, scope, budget);
                steps.iter().fold(base, |ty, step| ty.then(step))
            }
            Some(Def::Alias(ty, declarator)) => self.declared(*ty, *declarator, scope, budget),
            Some(Def::Using(path)) => Ty::of(format!("{}{args}", scoped(scope, path))),
            Some(Def::TypeParam(param)) => Ty::of(param.clone()),
            Some(Def::Variable(..) | Def::Opaque) => Ty::UNKNOWN,
            None => Ty::of(format!("{}{args}", scoped(scope, name))),
        }
    }

    /// Type of the value of an expression.
    fn value(&self, node: Node<'t>, scope: &str, budget: &Cell<u32>) -> Ty {
        if !spend(budget) {
            return Ty::UNKNOWN;
        }
        let child = |name: &str| node.child_by_field_name(name);
        let value_of = |child: Option<Node<'t>>| match child {
            Some(child) => self.value(child, scope, budget),
            None => Ty::UNKNOWN,
        };
        match node.kind() {
            "this" => match scope.rsplit("::").next() {
                None | Some("") => Ty::UNKNOWN,
                Some(class) => Ty::of(format!("@{scope}/{class}")).pointed(1),
            },
            "identifier" | "qualified_identifier" => self.path(node, scope, budget),
            "field_expression" => {
                let object = value_of(child("argument"));
                let object = match self.field(node, "operator") {
                    Some("->") => object.then("~"),
                    Some(".") => object,
                    _ => return Ty::UNKNOWN,
                };
                match self.member_name(child("field"), scope, budget) {
                    Some(name) => object.then(&name),
                    None => Ty::UNKNOWN,
                }
            }
            "call_expression" => self.call(node, scope, budget),
            "subscript_expression" => value_of(child("argument")).then("[]"),
            "pointer_expression" => match self.field(node, "operator") {
                Some("*") => value_of(child("argument")).then("*"),
                Some("&") => value_of(child("argument")).pointed(1),
                _ => Ty::UNKNOWN,
            },
            "parenthesized_expression" => value_of(node.named_child(0)),
            // `auto x{y};`
            "initializer_list" | "argument_list" if node.named_child_count() == 1 => {
                value_of(node.named_child(0))
            }
            "conditional_expression" => {
                let one = value_of(child("consequence"));
                match value_of(child("alternative")) {
                    other if one == other => one,
                    other if one.path == PLAIN => other,
                    other if other.path == PLAIN => one,
                    _ => Ty::UNKNOWN,
                }
            }
            "assignment_expression" => value_of(child("left")),
            "comma_expression" => value_of(child("right")),
            "cast_expression" | "compound_literal_expression" => match child("type") {
                Some(ty) => self.ty(ty, scope, budget),
                None => Ty::UNKNOWN,
            },
            "new_expression" => match child("type") {
                Some(ty) => self.ty(ty, scope, budget).pointed(1),
                None => Ty::UNKNOWN,
            },
            "binary_expression" => self.operation(node, scope, budget),
            "update_expression" => value_of(child("argument")),
            "unary_expression" => match self.field(node, "operator") {
                Some("!" | "not") => Ty::plain(),
                Some(op) => match value_of(child("argument")) {
                    ty if ty.path == PLAIN => ty,
                    ty => ty.then(&format!("operator{op}()")),
                },
                None => Ty::UNKNOWN,
            },
            "number_literal"
            | "true"
            | "false"
            | "char_literal"
            | "string_literal"
            | "concatenated_string"
            | "raw_string_literal"
            | "null"
            | "sizeof_expression"
            | "alignof_expression"
            | "lambda_expression" => Ty::plain(),
            _ => Ty::UNKNOWN,
        }
    }

    /// `at`, or `as<Motion>`.
    fn member_name(
        &self,
        field: Option<Node<'t>>,
        scope: &str,
        budget: &Cell<u32>,
    ) -> Option<String> {
        let mut field = field?;
        if field.kind() == "dependent_name" {
            field = field.named_child(0)?;
        }
        if field.kind() == "template_method" {
            let args = self.arguments(field.child_by_field_name("arguments")?, scope, budget);
            return Some(format!("{}{args}", self.field(field, "name")?));
        }
        let name = self.text(field)?;
        (field.kind() == "field_identifier").then(|| name.to_string())
    }

    /// `a - b`: what `operator-` gives.
    fn operation(&self, node: Node<'t>, scope: &str, budget: &Cell<u32>) -> Ty {
        let operator = self.field(node, "operator").unwrap_or("");
        if matches!(
            operator,
            "==" | "!=" | "<" | ">" | "<=" | ">=" | "&&" | "||" | "and" | "or"
        ) {
            return Ty::plain();
        }
        let side = |name| match node.child_by_field_name(name) {
            Some(side) => self.value(side, scope, budget),
            None => Ty::UNKNOWN,
        };
        let left = side("left");
        if left.path == PLAIN {
            // `2 * motion`
            return match side("right") {
                right if right.path == PLAIN => left,
                _ => Ty::UNKNOWN,
            };
        }
        // `<<` cannot be written in a path.
        if left.pointers > 0 {
            return if matches!(operator, "+" | "-") {
                left
            } else {
                Ty::UNKNOWN
            };
        }
        match operator {
            "+" | "-" | "*" | "/" | "%" | "&" | "|" | "^" => {
                left.then(&format!("operator{operator}()"))
            }
            _ => Ty::UNKNOWN,
        }
    }

    fn call(&self, node: Node<'t>, scope: &str, budget: &Cell<u32>) -> Ty {
        let Some(function) = node.child_by_field_name("function") else {
            return Ty::UNKNOWN;
        };
        let argument = |i: usize| {
            let args = node.child_by_field_name("arguments");
            match args.and_then(|args| args.named_child(i)) {
                Some(arg) => self.value(arg, scope, budget),
                None => Ty::UNKNOWN,
            }
        };
        match function.kind() {
            "primitive_type" | "sized_type_specifier" => Ty::plain(),
            "template_function"
                if self.field(function, "name").is_some_and(|name| {
                    matches!(
                        name,
                        "static_cast" | "dynamic_cast" | "const_cast" | "reinterpret_cast"
                    )
                }) =>
            {
                function
                    .child_by_field_name("arguments")
                    .and_then(|args| args.named_child(0))
                    .map_or(Ty::UNKNOWN, |ty| self.ty(ty, scope, budget))
            }
            "identifier" | "qualified_identifier" | "template_function" => {
                if let Some(name) = self.first_name(function)
                    && matches!(
                        self.decls.get(name, function.start_byte()),
                        Some(Def::Variable(..) | Def::Opaque)
                    )
                {
                    // What a lambda returns.
                    return Ty::UNKNOWN;
                }
                let name = self.text(function).unwrap_or("");
                match name.split('<').next().unwrap_or(name) {
                    "std::move" | "std::forward" | "std::as_const" | "std::ref" | "std::cref"
                    | "std::min" | "std::max" | "std::clamp" | "std::next" | "std::prev"
                    | "std::exchange" => argument(0),
                    "std::addressof" => argument(0).pointed(1),
                    _ => called(self.path(function, scope, budget)),
                }
            }
            "field_expression" => called(self.value(function, scope, budget)),
            _ => Ty::UNKNOWN,
        }
    }

    /// `a` in `a::b<c>`.
    fn first_name(&self, node: Node<'t>) -> Option<&'s str> {
        let first = match node.kind() {
            "qualified_identifier" => node.child_by_field_name("scope")?,
            _ => node,
        };
        match first.kind() {
            "template_type" | "template_function" => self.field(first, "name"),
            _ => self.text(first),
        }
    }

    /// `ExtractedEdge::receiver` of a call. `scope`: namespaces and classes around it.
    pub fn callee_receiver(&self, function: Node<'t>, scope: &str) -> Option<String> {
        let budget = Cell::new(EVAL_BUDGET);
        match function.kind() {
            "field_expression" => {
                let object = self.value(function.child_by_field_name("argument")?, scope, &budget);
                Some(match self.field(function, "operator") {
                    Some("->") => object.then("~").receiver(),
                    Some(".") if object.pointers == 0 => object.receiver(),
                    _ => "?".to_string(),
                })
            }
            "identifier" | "template_function" => {
                let name = self.first_name(function)?;
                Some(match self.decls.get(name, function.start_byte()) {
                    // `callback()`
                    Some(Def::Variable(Some(ty), Some(declarator), ..))
                        if is_function(*declarator) && !is_auto(*ty) =>
                    {
                        // `Motion make(x);` may also declare a function.
                        "?".to_string()
                    }
                    Some(Def::Variable(..) | Def::Opaque) => PLAIN.to_string(),
                    Some(Def::Using(path)) => match path.rsplit_once("::") {
                        Some((of, _)) => Ty::of(scoped(scope, of)).receiver(),
                        None => "@/".to_string(),
                    },
                    Some(Def::Alias(..) | Def::TypeParam(_)) => "?".to_string(),
                    None => format!("@{scope}/"),
                })
            }
            "qualified_identifier" => {
                let mut owner: Option<Ty> = None;
                let mut node = function;
                let mut is_absolute = false;
                for depth in 0..32 {
                    if node.kind() != "qualified_identifier" {
                        break;
                    }
                    match node.child_by_field_name("scope") {
                        Some(part) => {
                            let ty = match owner {
                                None if is_absolute => {
                                    Ty::of(format!("@{}", strip_template_args(self.text(part)?)))
                                }
                                None => self.path(part, scope, &budget),
                                Some(owner) => owner.then(&strip_template_args(self.text(part)?)),
                            };
                            owner = Some(ty);
                        }
                        None => is_absolute |= depth == 0,
                    }
                    node = node.child_by_field_name("name")?;
                }
                // `Base::draw()` is not redefined by the classes derived from `Base`.
                Some(match owner {
                    None => "@/".to_string(),
                    Some(owner) if owner.is_unknown() => "?".to_string(),
                    Some(owner) => owner.receiver() + "::",
                })
            }
            _ => None,
        }
    }
}

/// `a.cpp`, unlike a header.
pub fn is_source_file(name: &str) -> bool {
    let extension = name.rsplit('.').next().unwrap_or("");
    ["cpp", "cc", "cxx", "c++"]
        .iter()
        .any(|source| extension.eq_ignore_ascii_case(source))
}

/// What the function at the end of a path returns.
fn called(function: Ty) -> Ty {
    if function.is_unknown() || function.pointers > 0 || function.path == PLAIN {
        return Ty::UNKNOWN;
    }
    Ty::of(function.path + "()")
}

/// `path`, read in `scope`.
fn scoped(scope: &str, path: &str) -> String {
    match path.strip_prefix("::") {
        Some(path) => format!("@{path}"),
        None if scope.is_empty() => format!("@{path}"),
        None => format!("@{scope}/{path}"),
    }
}

fn is_auto(ty: Node) -> bool {
    ty.kind() == "placeholder_type_specifier"
}

/// `Motion make()`, unlike `Motion (*make)()`.
fn is_function(declarator: Node) -> bool {
    let mut node = Some(declarator);
    for _ in 0..32 {
        let Some(declarator) = node else { break };
        if declarator.kind() == "function_declarator" {
            return inner_declarator(declarator)
                .is_none_or(|d| d.kind() != "parenthesized_declarator");
        }
        node = inner_declarator(declarator);
    }
    false
}

fn spend(budget: &Cell<u32>) -> bool {
    let left = budget.get();
    budget.set(left.saturating_sub(1));
    left > 0
}
