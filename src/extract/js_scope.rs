//! What each name of a JavaScript or TypeScript file refers to, to tell `motion.at()` from
//! `array.at()`.
//!
//! Only the variables of the functions are followed here. What is declared at the top of a file
//! may be used by another one: the name is kept, and `receivers/js.rs` looks for it.
//!
//! Types are written like in `type_expr`, with:
//! - `"./motion.js"::Motion`: something of another module;
//! - `@inner@12`: function or class declared at line 12, inside of a function;
//! - `@{3}`: an object without a name, `{ a: 1 }`, whose members are `{3}::a`...;
//! - `%fn<@Motion>`: a function that returns a `Motion`; `!()` calls what is before it;
//! - `@Motion::new`: an object made by this class;
//! - `%=<@Motion>`: what a field is given first, before something else;
//! - `@~Motion`: a class of this name, wherever it is, named by a comment;
//! - `%|<@A,@B>`: one or the other; `%&<@A,@B>`: both at once;
//! - `%?<$T0,@Movable>`: a parameter of what is being read, and what any value for it must be;
//! - `%null`: nothing, `%string`, `%number`: something that has no method of the repository;
//! - `f(?)`: a call that receives something that it may give back;
//! - `define#0`: what the first argument must be, `::#.1` the second parameter of a function, and
//!   `forEach#0.1` the second parameter of the function given as first argument;
//! - `#await`: an array whose promises are waited for;
//! - a leading `=`: the thing itself (`=@make`) rather than what it is made of.

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use tree_sitter::Node;

use super::js::{is_callable_expr, strip_quotes, unwrap_expr};
use super::js_doc::{self, Doc};
use super::receiver::{Decls, join};

/// Longest description kept for a receiver or a type.
const MAX_TYPE_CHARS: usize = 240;
/// Nodes examined to understand one expression.
const EVAL_BUDGET: u32 = 96;
/// Objects without a name described in one file, and members described in each.
const MAX_OBJECTS: usize = 4000;
const MAX_MEMBERS: usize = 200;
/// Elements of an array that are looked at.
const MAX_ELEMENTS: usize = 6;
/// Name of the pseudo variable that holds the namespace around a node.
const NAMESPACE: &str = "<namespace>";

const UNKNOWN: &str = "?";
const NULL: &str = "%null";
const NUMBER: &str = "%number";
const STRING: &str = "%string";

enum Def<'t> {
    /// Already described.
    Text(String),
    Variable(usize),
    /// `type W = Motion;` in a function.
    Alias(Node<'t>),
    /// `$T0`: parameter of a class or of an alias, `$F0`: of a function, then its constraint.
    TypeParam(String, Option<Node<'t>>),
    /// `this` in a class that has parameters.
    Class(String, Node<'t>),
    /// The object that holds a method.
    Object(Node<'t>),
    Value(Node<'t>),
    Opaque,
}

/// Where a function or an object is written, when that says what it is.
#[derive(Clone)]
struct Context<'t> {
    from: From<'t>,
    /// `handlers`, `walk` in `define({ handlers: { walk(motion) {} } })`.
    keys: Rc<[String]>,
}

#[derive(Clone, Copy)]
enum From<'t> {
    /// Argument of a call or of a `new`.
    Argument(Node<'t>, usize),
    /// `const walk: Step = ...`
    Type(Node<'t>),
}

#[derive(Default)]
struct Variable<'t> {
    ty: Option<Node<'t>>,
    /// Type written in a comment.
    doc: Option<String>,
    value: Option<Node<'t>>,
    /// Values that it is given later.
    assigned: Vec<Node<'t>>,
    /// Where the function of which this is a parameter is given, and the place of the parameter.
    callback: Option<(Context<'t>, usize)>,
    is_parameter: bool,
    /// From the value to the variable: `[]`, `#0`, a member.
    steps: Vec<String>,
}

pub struct JsScopes<'t, 's> {
    source: &'s str,
    decls: Decls<Def<'t>>,
    variables: Vec<Variable<'t>>,
    facts: Vec<Fact<'t>>,
    /// `x = new Motion()`, to add to the variables once they are all known.
    assignments: Vec<(Node<'t>, Node<'t>)>,
    /// By function: what it returns.
    returns: HashMap<usize, Vec<Node<'t>>>,
    comments: HashMap<usize, Node<'t>>,
    /// By function given to a call.
    contexts: HashMap<usize, Context<'t>>,
    /// Objects without a name, in the order in which they were met.
    objects: RefCell<Vec<Node<'t>>>,
    object_places: RefCell<HashMap<usize, usize>>,
    has_errors: bool,
    is_module: bool,
    /// What follows is for the other declarations, and not for the calls.
    writes_facts: bool,
    /// What is declared or imported at the top of the file.
    names: HashSet<String>,
    /// Names of the top of the file that are given something again.
    replaced: Vec<String>,
}

struct Fact<'t> {
    name: String,
    source: Source<'t>,
    trust: Trust,
}

/// The type that is declared is worth more than the values that are given.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Trust {
    /// `this.cache = ...` anywhere else than in the constructor.
    Assigned,
    /// In the constructor, or by the declaration of a field.
    Initial,
    Declared,
}

enum Source<'t> {
    Text(String),
    Type(Node<'t>),
    Value(Node<'t>),
    /// `Motion.prototype.at = ...`: the owner, and what it is given.
    Member(Node<'t>, Node<'t>),
    /// What a function returns.
    Return(Node<'t>),
    Variable(usize),
}

#[derive(Clone)]
struct Place<'t> {
    /// Classes and namespaces around the node, as in the names of the symbols.
    prefix: Rc<str>,
    namespace: Rc<str>,
    function: Option<usize>,
    /// Where the innermost block and the innermost function start and end.
    block: (usize, usize),
    body: (usize, usize),
    /// The object of which the node is a direct member.
    object: Option<Node<'t>>,
    /// The next block is the body of a namespace.
    opens_namespace: bool,
    in_constructor: bool,
}

impl<'t, 's> JsScopes<'t, 's> {
    pub fn collect(root: Node<'t>, source: &'s str) -> Self {
        let mut scopes = Self {
            source,
            decls: Decls::new(),
            variables: Vec::new(),
            facts: Vec::new(),
            assignments: Vec::new(),
            returns: HashMap::new(),
            comments: HashMap::new(),
            contexts: HashMap::new(),
            objects: RefCell::default(),
            object_places: RefCell::default(),
            has_errors: root.has_error(),
            is_module: false,
            writes_facts: false,
            names: HashSet::new(),
            replaced: Vec::new(),
        };
        let all = (0, source.len() + 1);
        let mut levels = vec![(
            Place {
                prefix: Rc::from(""),
                namespace: Rc::from(""),
                function: None,
                block: all,
                body: all,
                object: None,
                opens_namespace: false,
                in_constructor: false,
            },
            None,
        )];
        let mut tree = root.walk();
        while let Some((place, comment)) = levels.last_mut() {
            let node = tree.node();
            if node.kind() == "comment" {
                *comment = Some(node);
            } else if node.is_named()
                && let Some(comment) = comment.take()
            {
                scopes.comments.insert(node.id(), comment);
            }
            // Most nodes are leaves, that declare nothing.
            let inner = if node.child_count() == 0 {
                place.clone()
            } else {
                let place = place.clone();
                scopes.enter(node, &place)
            };
            if tree.goto_first_child() {
                levels.push((inner, None));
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
        scopes.read_typedefs(root);
        for (name, value) in std::mem::take(&mut scopes.assignments) {
            let text = scopes.text(name);
            match scopes.decls.get_mut(text, name.start_byte()) {
                Some(Def::Variable(variable)) => scopes.variables[*variable].assigned.push(value),
                // A function that is replaced by another one.
                Some(def @ Def::Text(_)) => *def = Def::Opaque,
                Some(_) => {}
                None => scopes.replaced.push(text.to_string()),
            }
        }
        let returns: HashSet<&str> = scopes.facts.iter().map(|fact| fact.name.as_str()).collect();
        let mut replaced = std::mem::take(&mut scopes.replaced);
        replaced.retain(|name| returns.contains(format!("{name}()").as_str()));
        for name in replaced {
            scopes.add_fact(name, Source::Text(format!("={UNKNOWN}")));
        }
        scopes
    }

    /// Records what a node declares, and gives the place of its children.
    fn enter(&mut self, node: Node<'t>, place: &Place<'t>) -> Place<'t> {
        let mut inner = place.clone();
        inner.object = None;
        inner.opens_namespace = false;
        match node.kind() {
            "import_statement" => self.add_import(node),
            "export_statement" => self.add_export(node, place),
            "internal_module" | "module" => self.enter_namespace(node, place, &mut inner),
            "class_declaration" | "abstract_class_declaration" => {
                let path = self.declare(node, place);
                self.enter_class(node, path, &mut inner);
            }
            "class" => self.enter_class(node, None, &mut inner),
            "interface_declaration" => {
                if let Some(path) = self.declare(node, place) {
                    self.add_type_params(node, 'T');
                    self.add_interface(node, &path);
                    inner.prefix = Rc::from(path);
                }
            }
            "type_alias_declaration" => self.add_alias(node, place),
            "enum_declaration" => {
                self.declare(node, place);
            }
            "function_declaration" | "generator_function_declaration" => {
                self.hand_comment(node, node);
                if let Some(path) = self.declare(node, place) {
                    self.add_fact(format!("{path}()"), Source::Return(node));
                    self.add_param_types(node, &path);
                    if self.text_of(node, "name").is_some_and(starts_uppercase) {
                        // `function Motion() { this.cache = ...; }`
                        let this = Def::Text(format!("@{path}"));
                        self.decls
                            .add("this", node.start_byte(), node.end_byte(), this);
                    } else {
                        self.hide_this(node);
                    }
                }
                self.enter_function(node, &mut inner);
                inner.in_constructor = self.text_of(node, "name").is_some_and(starts_uppercase);
            }
            "function_signature" => {
                if let Some(path) = self.declare(node, place) {
                    if is_global(node) {
                        let itself = Source::Text(format!("=@{path}"));
                        self.add_fact(format!("window::{path}"), itself);
                    }
                    self.add_type_params(node, 'F');
                    self.add_fact(format!("{path}()"), Source::Return(node));
                    self.add_param_types(node, &path);
                }
            }
            "function_expression" | "generator_function" => {
                match place.object {
                    Some(object) => self.decls.add(
                        "this",
                        node.start_byte(),
                        node.end_byte(),
                        Def::Object(object),
                    ),
                    None => self.hide_this(node),
                }
                self.enter_function(node, &mut inner);
            }
            "arrow_function" => self.enter_function(node, &mut inner),
            "method_definition" => {
                if let Some(object) = place.object {
                    self.decls.add(
                        "this",
                        node.start_byte(),
                        node.end_byte(),
                        Def::Object(object),
                    );
                }
                self.enter_function(node, &mut inner);
                inner.in_constructor = self.text_of(node, "name") == Some("constructor");
            }
            "statement_block" | "for_statement" | "switch_body" | "class_static_block" => {
                inner.block = (node.start_byte(), node.end_byte());
                if place.opens_namespace {
                    inner.body = inner.block;
                }
            }
            "for_in_statement" => {
                inner.block = (node.start_byte(), node.end_byte());
                self.add_loop(node, &inner);
            }
            "catch_clause" => {
                inner.block = (node.start_byte(), node.end_byte());
                if let Some(param) = node.child_by_field_name("parameter") {
                    let range = inner.block;
                    self.add_pattern(param, &mut Vec::new(), None, &mut |scopes, name, _| {
                        scopes.decls.add(name, range.0, range.1, Def::Opaque);
                    });
                }
            }
            "lexical_declaration" | "variable_declaration" => self.add_variables(node, place),
            "return_statement" => {
                if let (Some(function), Some(value)) = (place.function, node.named_child(0)) {
                    self.returns.entry(function).or_default().push(value);
                }
            }
            "expression_statement" => {
                if let Some(assignment) = node
                    .named_child(0)
                    .filter(|n| n.kind() == "assignment_expression")
                {
                    self.hand_comment(node, assignment);
                }
            }
            "assignment_expression" => self.add_assignment(node, place),
            "object" => {
                inner.object = Some(node);
                self.hand_context(node);
            }
            "array" => self.hand_context(node),
            "satisfies_expression" => {
                if let (Some(value), Some(ty)) = (node.named_child(0), node.named_child(1)) {
                    self.add_context(value, From::Type(ty), Rc::new([]));
                }
            }
            "index_signature" => {
                // `[K in keyof Motions]: ...`
                let mut cursor = node.walk();
                let clause = node
                    .named_children(&mut cursor)
                    .find(|child| child.kind() == "mapped_type_clause");
                if let Some(name) = clause.and_then(|clause| self.text_of(clause, "name")) {
                    let def = Def::TypeParam(UNKNOWN.to_string(), None);
                    self.decls
                        .add(name, node.start_byte(), node.end_byte(), def);
                }
            }
            "pair" => {
                inner.object = place.object;
                if let Some(value) = node.child_by_field_name("value") {
                    self.hand_comment(node, value);
                }
            }
            "call_expression" | "new_expression" => self.add_callbacks(node),
            _ => {}
        }
        inner
    }

    fn text(&self, node: Node) -> &'s str {
        self.source
            .get(node.start_byte()..node.end_byte())
            .unwrap_or("")
            .trim()
    }

    fn text_of(&self, node: Node, field: &str) -> Option<&'s str> {
        node.child_by_field_name(field)
            .map(|child| self.text(child))
            .filter(|text| !text.is_empty())
    }

    /// `#cache`, `cache` or `'cache'`; nothing for `[key]`.
    fn member_name(&self, node: Option<Node>) -> Option<&'s str> {
        let node = node.filter(|node| node.kind() != "computed_property_name")?;
        let name = strip_quotes(self.text(node));
        let is_plain = !name.is_empty()
            && !name.contains([':', '<', '>', '(', ',', '@', '"', '|'])
            && !name.contains(char::is_whitespace);
        is_plain.then_some(name)
    }

    fn add_fact(&mut self, name: String, source: Source<'t>) {
        self.names.insert(name.clone());
        self.facts.push(Fact {
            name,
            source,
            trust: Trust::Declared,
        });
    }

    fn add_variable(&mut self, variable: Variable<'t>) -> usize {
        self.variables.push(variable);
        self.variables.len() - 1
    }

    /// The comment of a statement says what is declared in it.
    fn hand_comment(&mut self, from: Node<'t>, to: Node<'t>) {
        if let Some(comment) = self.comments.get(&from.id()) {
            self.comments.insert(to.id(), *comment);
        }
    }

    fn doc(&self, node: Node, budget: &Cell<u32>) -> Doc {
        match self.comments.get(&node.id()) {
            Some(comment) => js_doc::read(self.text(*comment), &|name| {
                self.commented_name(name, node.start_byte(), budget)
            }),
            None => Doc::default(),
        }
    }

    /// `@typedef` and `@import`, in any comment of the file.
    fn read_typedefs(&mut self, root: Node<'t>) {
        let mut found = Vec::new();
        let mut names = Vec::new();
        let mut comments = Vec::new();
        for comment in self
            .source
            .match_indices("/**")
            .filter_map(|(at, _)| self.source[at..].split_inclusive("*/").next())
            .filter(|comment| comment.contains("@typedef") || comment.contains("@import"))
        {
            // The names that they declare may be used by the other ones.
            let read = js_doc::read(comment, &|_| UNKNOWN.to_string());
            names.extend(read.typedefs.into_iter().map(|(name, _)| name));
            comments.push(comment);
        }
        self.names.extend(names);
        for comment in comments {
            let read = js_doc::read(comment, &|name| {
                self.commented_name(name, root.start_byte(), &Cell::new(EVAL_BUDGET))
            });
            found.extend(read.typedefs);
        }
        for (name, ty) in found {
            self.add_fact(name, Source::Text(ty));
        }
    }

    /// Path of a declaration, made visible under its name.
    fn declare(&mut self, node: Node<'t>, place: &Place<'t>) -> Option<String> {
        let name = self.text_of(node, "name")?;
        let is_function = node.kind().contains("function");
        let is_local = place.function.is_some();
        let path = if is_local && is_function {
            let line = node.start_position().row + 1;
            join(&place.prefix, &format!("{name}@{line}"))
        } else {
            join(&place.prefix, name)
        };
        if is_local {
            let (from, to) = place.block;
            self.decls
                .add(name, from, to, Def::Text(format!("@{path}")));
        } else {
            self.names.insert(name.to_string());
        }
        Some(path)
    }

    fn hide_this(&mut self, function: Node<'t>) {
        self.decls.add(
            "this",
            function.start_byte(),
            function.end_byte(),
            Def::Opaque,
        );
    }

    fn add_import(&mut self, node: Node<'t>) {
        self.is_module = true;
        let Some(clause) = node.named_child(0) else {
            return;
        };
        let module = node
            .child_by_field_name("source")
            .or_else(|| clause.child_by_field_name("source"))
            .map(|source| self.module(source));
        let Some(module) = module else { return };
        let mut cursor = clause.walk();
        for part in clause.named_children(&mut cursor) {
            match part.kind() {
                // `import x = require('./x')`
                "identifier" if clause.kind() == "import_require_clause" => {
                    self.add_fact(self.text(part).to_string(), Source::Text(module.clone()));
                }
                "identifier" => {
                    let path = format!("{module}::default");
                    self.add_fact(self.text(part).to_string(), Source::Text(path));
                }
                "namespace_import" => {
                    if let Some(name) = part.named_child(0) {
                        self.add_fact(self.text(name).to_string(), Source::Text(module.clone()));
                    }
                }
                "named_imports" => {
                    let mut cursor = part.walk();
                    for specifier in part.named_children(&mut cursor) {
                        let Some(name) = self.member_name(specifier.child_by_field_name("name"))
                        else {
                            continue;
                        };
                        let own = self.text_of(specifier, "alias").unwrap_or(name);
                        let path = format!("{module}::{name}");
                        self.add_fact(own.to_string(), Source::Text(path));
                    }
                }
                _ => {}
            }
        }
    }

    /// `"./motion.js"`, from the string that names a module.
    fn module(&self, source: Node) -> String {
        format!("\"{}\"", strip_quotes(self.text(source)).replace('"', ""))
    }

    fn add_export(&mut self, node: Node<'t>, place: &Place<'t>) {
        self.is_module = true;
        let source = node
            .child_by_field_name("source")
            .map(|source| self.module(source));
        let mut cursor = node.walk();
        let mut is_default = false;
        let mut is_whole = source.is_some();
        for child in node.children(&mut cursor) {
            match child.kind() {
                "default" => is_default = true,
                "export_clause" => {
                    is_whole = false;
                    let mut cursor = child.walk();
                    for specifier in child.named_children(&mut cursor) {
                        let Some(name) = self.member_name(specifier.child_by_field_name("name"))
                        else {
                            continue;
                        };
                        let own = self.member_name(specifier.child_by_field_name("alias"));
                        let own = own.unwrap_or(name);
                        let target = match &source {
                            Some(module) => format!("{module}::{name}"),
                            None if own == name => continue,
                            None => format!("=@{name}"),
                        };
                        self.add_fact(format!("^{own}"), Source::Text(target));
                    }
                }
                "namespace_export" => {
                    is_whole = false;
                    if let (Some(module), Some(name)) =
                        (&source, self.member_name(child.named_child(0)))
                    {
                        self.add_fact(format!("^{name}"), Source::Text(module.clone()));
                    }
                }
                // `export = Motion;`
                "=" => {
                    if let Some(value) = child.next_named_sibling() {
                        self.add_fact("^=".to_string(), Source::Value(value));
                    }
                }
                _ => {}
            }
        }
        if let Some(module) = source.filter(|_| is_whole) {
            self.add_fact("^*".to_string(), Source::Text(module));
        }
        if let Some(declaration) = node.child_by_field_name("declaration") {
            self.hand_comment(node, declaration);
            if is_default && let Some(name) = self.text_of(declaration, "name") {
                let path = format!("=@{}", join(&place.prefix, name));
                self.add_fact("^default".to_string(), Source::Text(path));
            }
        }
        if let Some(value) = node.child_by_field_name("value") {
            self.hand_comment(node, value);
            self.add_fact("^default".to_string(), Source::Value(value));
        }
    }

    fn enter_namespace(&mut self, node: Node<'t>, place: &Place<'t>, inner: &mut Place<'t>) {
        let Some(name) = node.child_by_field_name("name") else {
            return;
        };
        let path = join(&place.prefix, strip_quotes(self.text(name)));
        if let Some((first, _)) = path.split_once('.')
            && name.kind() != "string"
        {
            // `namespace a.b` is indexed under this name only.
            self.add_fact(first.to_string(), Source::Text(UNKNOWN.to_string()));
        }
        inner.prefix = Rc::from(path.as_str());
        inner.opens_namespace = true;
        if name.kind() != "string" {
            inner.namespace = Rc::clone(&inner.prefix);
            self.decls.add(
                NAMESPACE,
                node.start_byte(),
                node.end_byte(),
                Def::Text(path),
            );
        }
    }

    fn enter_class(&mut self, node: Node<'t>, path: Option<String>, inner: &mut Place<'t>) {
        let Some(body) = node.child_by_field_name("body") else {
            return;
        };
        let path = path.or_else(|| self.class_paths(node));
        let (from, to) = (body.start_byte(), body.end_byte());
        self.add_type_params(node, 'T');
        let Some(path) = path else {
            self.decls.add("this", from, to, Def::Opaque);
            return;
        };
        self.decls.add("this", from, to, this_of(node, &path));
        let mut cursor = node.walk();
        if let Some(heritage) = node
            .named_children(&mut cursor)
            .find(|child| child.kind() == "class_heritage")
        {
            self.add_fact(join(&path, "^"), Source::Value(heritage));
        }
        let mut cursor = body.walk();
        let mut comment = None;
        for member in body.named_children(&mut cursor) {
            if member.kind() == "comment" {
                comment = Some(member);
                continue;
            }
            if let Some(comment) = comment.take() {
                self.comments.insert(member.id(), comment);
            }
            self.add_member(member, &path);
        }
        inner.prefix = Rc::from(path);
    }

    /// `const Motion = class { ... }`, already named by `add_variables`.
    fn class_paths(&self, node: Node<'t>) -> Option<String> {
        self.facts
            .iter()
            .rev()
            .take(64)
            .find_map(|fact| match fact.source {
                Source::Text(ref text) if fact.name == format!("<{}>", node.id()) => {
                    Some(text.clone())
                }
                _ => None,
            })
    }

    /// A member of a class or of an interface.
    fn add_member(&mut self, member: Node<'t>, owner: &str) {
        match member.kind() {
            "method_definition" | "abstract_method_signature" | "method_signature" => {
                let Some(name) = self.member_name(member.child_by_field_name("name")) else {
                    return;
                };
                let mut cursor = member.walk();
                let mut words = member
                    .children(&mut cursor)
                    .map(|child| child.kind())
                    .take_while(|kind| !kind.contains("identifier"));
                if let Some(accessor) = words.find(|kind| matches!(*kind, "get" | "set")) {
                    if accessor == "get" {
                        self.add_fact(join(owner, name), Source::Return(member));
                    }
                    return;
                }
                if name == "constructor"
                    && let Some(params) = member.child_by_field_name("parameters")
                {
                    self.add_parameter_properties(params, owner);
                }
                if member.kind() != "method_definition" {
                    self.add_type_params(member, 'F');
                }
                self.add_fact(format!("{owner}::{name}()"), Source::Return(member));
                self.add_param_types(member, &join(owner, name));
            }
            "public_field_definition" | "field_definition" | "property_signature" => {
                let name = member
                    .child_by_field_name("name")
                    .or_else(|| member.child_by_field_name("property"));
                let Some(name) = self.member_name(name) else {
                    return;
                };
                let value = member.child_by_field_name("value");
                if let Some(value) = value {
                    self.hand_comment(member, value);
                    self.hand_comment(member, unwrap_expr(value));
                }
                let ty = member.child_by_field_name("type");
                if let Some(function) = value.map(unwrap_expr).filter(|v| is_callable_expr(*v))
                    && ty.is_none()
                {
                    // Indexed as a method.
                    self.add_fact(format!("{owner}::{name}()"), Source::Return(function));
                    self.add_param_types(function, &join(owner, name));
                    return;
                }
                let doc = self.doc_later(member);
                let variable = self.add_variable(Variable {
                    ty,
                    doc,
                    value,
                    ..Variable::default()
                });
                self.facts.push(Fact {
                    name: join(owner, name),
                    source: Source::Variable(variable),
                    trust: match ty {
                        Some(_) => Trust::Declared,
                        None => Trust::Initial,
                    },
                });
            }
            "index_signature" => {
                if let Some(ty) = member.child_by_field_name("type") {
                    self.add_fact(join(owner, "[]"), Source::Type(ty));
                }
            }
            _ => {}
        }
    }

    /// Marks a variable whose type is in a comment: names are not all known yet.
    fn doc_later(&self, node: Node<'t>) -> Option<String> {
        self.comments
            .get(&node.id())
            .is_some_and(|comment| self.text(*comment).contains("@type"))
            .then(|| node.id().to_string())
    }

    /// `constructor(private motion: Motion)` declares a field.
    fn add_parameter_properties(&mut self, params: Node<'t>, owner: &str) {
        let mut cursor = params.walk();
        for param in params.named_children(&mut cursor) {
            let mut cursor = param.walk();
            let is_property = param.children(&mut cursor).any(|child| {
                matches!(
                    child.kind(),
                    "accessibility_modifier" | "readonly" | "override_modifier"
                )
            });
            let pattern = param.child_by_field_name("pattern");
            if let Some(name) = pattern.filter(|p| is_property && p.kind() == "identifier") {
                let variable = self.add_variable(Variable {
                    ty: param.child_by_field_name("type"),
                    value: param.child_by_field_name("value"),
                    ..Variable::default()
                });
                let name = join(owner, self.text(name));
                self.add_fact(name, Source::Variable(variable));
            }
        }
    }

    fn add_interface(&mut self, node: Node<'t>, path: &str) {
        let mut cursor = node.walk();
        if let Some(bases) = node
            .named_children(&mut cursor)
            .find(|child| child.kind() == "extends_type_clause")
        {
            self.add_fact(join(path, "^"), Source::Value(bases));
        }
        if let Some(body) = node.child_by_field_name("body") {
            let (from, to) = (body.start_byte(), body.end_byte());
            self.decls.add("this", from, to, this_of(node, path));
            let is_window = path == "Window" && is_global(node);
            let mut cursor = body.walk();
            for member in body.named_children(&mut cursor) {
                self.add_member(member, path);
                if let Some(name) = self.text_of(member, "name").filter(|_| is_window) {
                    self.add_fact(
                        format!("window::{name}"),
                        match member.child_by_field_name("type") {
                            Some(ty) => Source::Type(ty),
                            None => Source::Text(format!("=@Window::{name}")),
                        },
                    );
                }
            }
        }
    }

    fn add_alias(&mut self, node: Node<'t>, place: &Place<'t>) {
        let (Some(name), Some(value)) = (
            self.text_of(node, "name"),
            node.child_by_field_name("value"),
        ) else {
            return;
        };
        self.add_type_params(node, 'T');
        if place.function.is_some() {
            let (from, to) = place.block;
            self.decls.add(name, from, to, Def::Alias(value));
        } else {
            self.add_fact(join(&place.prefix, name), Source::Type(value));
        }
    }

    fn add_type_params(&mut self, node: Node<'t>, kind: char) {
        let Some(params) = node.child_by_field_name("type_parameters") else {
            return;
        };
        let mut cursor = params.walk();
        for (i, param) in params
            .named_children(&mut cursor)
            .filter(|param| param.kind() == "type_parameter")
            .enumerate()
        {
            let Some(name) = self.text_of(param, "name") else {
                continue;
            };
            let constraint = param
                .child_by_field_name("constraint")
                .and_then(|constraint| constraint.named_child(0));
            let def = Def::TypeParam(format!("${kind}{i}"), constraint);
            self.decls
                .add(name, node.start_byte(), node.end_byte(), def);
        }
    }

    fn enter_function(&mut self, node: Node<'t>, inner: &mut Place<'t>) {
        inner.function = Some(node.id());
        inner.in_constructor = false;
        inner.body = (node.start_byte(), node.end_byte());
        inner.block = inner.body;
        self.add_type_params(node, 'F');
        if let Some(this) = params_with_this(node).find(is_this)
            && let Some(ty) = this.child_by_field_name("type")
        {
            let (from, to) = inner.body;
            self.decls.add("this", from + 1, to, Def::Alias(ty));
        }
        let callback = self.contexts.get(&node.id()).cloned();
        let has_doc = self.comments.contains_key(&node.id());
        for (i, param) in params_of(node).into_iter().enumerate() {
            let pattern = param.child_by_field_name("pattern").unwrap_or(param);
            let ty = param.child_by_field_name("type");
            let (pattern, value) = match pattern.kind() {
                "assignment_pattern" => (
                    pattern.child_by_field_name("left").unwrap_or(pattern),
                    pattern.child_by_field_name("right"),
                ),
                _ => (pattern, param.child_by_field_name("value")),
            };
            let (from, to) = inner.body;
            self.add_pattern(
                pattern,
                &mut Vec::new(),
                None,
                &mut |scopes, name, steps| {
                    let variable = scopes.add_variable(Variable {
                        ty,
                        // `node/name`: to look for in the comment of the function.
                        doc: (ty.is_none() && has_doc && steps.is_empty())
                            .then(|| format!("{}/{name}", node.id())),
                        value,
                        callback: callback.clone().map(|context| (context, i)),
                        is_parameter: true,
                        steps: steps.to_vec(),
                        ..Variable::default()
                    });
                    scopes.decls.add(name, from, to, Def::Variable(variable));
                },
            );
        }
    }

    /// Calls `add` with each name of `{ a, b: [c] }`, and the steps that lead to it.
    fn add_pattern(
        &mut self,
        pattern: Node<'t>,
        steps: &mut Vec<String>,
        depth: Option<u32>,
        add: &mut dyn FnMut(&mut Self, &'s str, &[String]),
    ) {
        let depth = depth.unwrap_or(16);
        if depth == 0 {
            return;
        }
        match pattern.kind() {
            "identifier" | "shorthand_property_identifier_pattern" => {
                let name = self.text(pattern);
                if pattern.kind() == "identifier" {
                    add(self, name, steps);
                } else {
                    steps.push(name.to_string());
                    add(self, name, steps);
                    steps.pop();
                }
            }
            "object_pattern" => {
                let mut cursor = pattern.walk();
                for part in pattern.named_children(&mut cursor) {
                    match part.kind() {
                        "pair_pattern" => {
                            let key = self.member_name(part.child_by_field_name("key"));
                            let Some(value) = part.child_by_field_name("value") else {
                                continue;
                            };
                            steps.push(key.unwrap_or("?").to_string());
                            self.add_pattern(value, steps, Some(depth - 1), add);
                            steps.pop();
                        }
                        "object_assignment_pattern" => {
                            if let Some(left) = part.child_by_field_name("left") {
                                self.add_pattern(left, steps, Some(depth - 1), add);
                            }
                        }
                        "rest_pattern" => {
                            if let Some(name) = part.named_child(0) {
                                steps.push("?".to_string());
                                self.add_pattern(name, steps, Some(depth - 1), add);
                                steps.pop();
                            }
                        }
                        _ => self.add_pattern(part, steps, Some(depth - 1), add),
                    }
                }
            }
            "array_pattern" => {
                let mut cursor = pattern.walk();
                let mut index = 0;
                for part in pattern.children(&mut cursor) {
                    match part.kind() {
                        "," => index += 1,
                        "[" | "]" | "comment" => {}
                        "rest_pattern" => {
                            if let Some(name) = part.named_child(0) {
                                self.add_pattern(name, steps, Some(depth - 1), add);
                            }
                        }
                        _ => {
                            steps.push(format!("#{index}"));
                            self.add_pattern(part, steps, Some(depth - 1), add);
                            steps.pop();
                        }
                    }
                }
            }
            "assignment_pattern" => {
                if let Some(left) = pattern.child_by_field_name("left") {
                    self.add_pattern(left, steps, Some(depth - 1), add);
                }
            }
            "rest_pattern" => {
                if let Some(name) = pattern.named_child(0) {
                    self.add_pattern(name, steps, Some(depth - 1), add);
                }
            }
            _ => {}
        }
    }

    fn add_loop(&mut self, node: Node<'t>, inner: &Place<'t>) {
        let (Some(left), Some(right)) = (
            node.child_by_field_name("left"),
            node.child_by_field_name("right"),
        ) else {
            return;
        };
        if node.child_by_field_name("kind").is_none() {
            return;
        }
        let is_of = self.text_of(node, "operator") == Some("of");
        let (from, to) = inner.block;
        let mut steps = vec![if is_of { "[]" } else { "?" }.to_string()];
        self.add_pattern(left, &mut steps, None, &mut |scopes, name, steps| {
            let variable = scopes.add_variable(Variable {
                value: Some(right),
                steps: steps.to_vec(),
                ..Variable::default()
            });
            scopes.decls.add(name, from, to, Def::Variable(variable));
        });
    }

    fn add_variables(&mut self, node: Node<'t>, place: &Place<'t>) {
        let is_local = place.function.is_some();
        let is_top = !is_local && place.block == place.body;
        let range = match node.kind() {
            "lexical_declaration" => place.block,
            _ => place.body,
        };
        let mut cursor = node.walk();
        let declarators: Vec<Node<'t>> = node
            .named_children(&mut cursor)
            .filter(|child| child.kind() == "variable_declarator")
            .collect();
        let is_alone = declarators.len() == 1;
        for declarator in declarators {
            let Some(pattern) = declarator.child_by_field_name("name") else {
                continue;
            };
            self.hand_comment(node, declarator);
            let ty = declarator.child_by_field_name("type");
            if let Some(ty) = ty.filter(|_| is_global(node) && pattern.kind() == "identifier") {
                let name = self.text(pattern);
                self.add_fact(format!("window::{name}"), Source::Type(ty));
            }
            let value = declarator.child_by_field_name("value");
            let unwrapped = value.map(unwrap_expr);
            if let Some(value) = unwrapped {
                self.hand_comment(declarator, value);
            }
            if pattern.kind() == "identifier"
                && let Some(value) = unwrapped
                && (is_callable_expr(value) || value.kind() == "class")
            {
                // Indexed as a function or as a class.
                let name = self.text(pattern);
                let mut path = join(&place.prefix, name);
                if is_local {
                    let span = if is_alone { node } else { declarator };
                    if value.kind() != "class" {
                        path = format!("{path}@{}", span.start_position().row + 1);
                    }
                    let def = Def::Text(format!("@{path}"));
                    self.decls.add(name, range.0, range.1, def);
                } else {
                    self.names.insert(path.clone());
                }
                if value.kind() == "class" {
                    let mark = format!("<{}>", value.id());
                    self.add_fact(mark, Source::Text(path));
                } else {
                    self.add_fact(format!("{path}()"), Source::Return(value));
                    self.add_param_types(value, &path);
                    if let Some(ty) = declarator.child_by_field_name("type") {
                        self.add_context(value, From::Type(ty), Rc::new([]));
                    }
                }
                continue;
            }
            if let (Some(value), Some(ty)) = (unwrapped, ty) {
                self.add_context(value, From::Type(ty), Rc::new([]));
            }
            let doc = self.doc_later(declarator);
            let prefix = Rc::clone(&place.prefix);
            self.add_pattern(
                pattern,
                &mut Vec::new(),
                None,
                &mut |scopes, name, steps| {
                    let variable = scopes.add_variable(Variable {
                        ty,
                        doc: doc.clone(),
                        value,
                        steps: steps.to_vec(),
                        ..Variable::default()
                    });
                    if is_top {
                        scopes.add_fact(join(&prefix, name), Source::Variable(variable));
                    }
                    if !is_top || value.is_none() {
                        // At the top of a file, only to know what it is given later.
                        scopes
                            .decls
                            .add(name, range.0, range.1, Def::Variable(variable));
                    }
                },
            );
        }
    }

    fn add_assignment(&mut self, node: Node<'t>, place: &Place<'t>) {
        let (Some(left), Some(right)) = (
            node.child_by_field_name("left"),
            node.child_by_field_name("right"),
        ) else {
            return;
        };
        self.hand_comment(node, right);
        if left.kind() == "identifier" {
            self.assignments.push((left, right));
            return;
        }
        let (Some(object), Some(name)) = (
            left.child_by_field_name("object"),
            self.member_name(left.child_by_field_name("property")),
        ) else {
            return;
        };
        if left.kind() != "member_expression" {
            return;
        }
        let is_function = is_callable_expr(unwrap_expr(right));
        let owner = self.text(object);
        let (owner, is_prototype) = match owner.strip_suffix(".prototype") {
            Some(owner) => (owner, true),
            None => (owner, false),
        };
        match (owner, name) {
            ("module", "exports") => {
                self.is_module = true;
                self.add_fact("^=".to_string(), Source::Value(right));
            }
            ("exports" | "module.exports", _) => {
                self.is_module = true;
                let is_symbol = is_function && place.function.is_none();
                if is_symbol {
                    // Indexed as a function.
                    let path = join(&place.prefix, name);
                    self.add_fact(format!("{path}()"), Source::Return(unwrap_expr(right)));
                } else {
                    self.add_fact(format!("^{name}"), Source::Value(right));
                }
            }
            ("window" | "globalThis" | "self" | "global", _) => {
                self.add_fact(format!("window::{name}"), Source::Value(right));
            }
            ("this", _) => {
                let doc = self.doc_later(node);
                let variable = self.add_variable(Variable {
                    value: Some(right),
                    doc,
                    ..Variable::default()
                });
                let trust = match place.in_constructor {
                    _ if self.variables[variable].doc.is_some() => Trust::Declared,
                    true => Trust::Initial,
                    false => Trust::Assigned,
                };
                // The class is only known once every `this` is.
                self.facts.push(Fact {
                    name: format!("<this>{}::{name}", left.start_byte()),
                    source: Source::Variable(variable),
                    trust,
                });
            }
            _ => {
                if is_prototype && is_function {
                    self.decls.add(
                        "this",
                        right.start_byte() + 1,
                        right.end_byte(),
                        Def::Value(object),
                    );
                }
                let is_base = name == "prototype";
                if is_base || is_prototype || is_function {
                    self.facts.push(Fact {
                        name: if is_base { "^" } else { name }.to_string(),
                        source: Source::Member(object, right),
                        trust: Trust::Assigned,
                    });
                }
            }
        }
    }

    fn add_callbacks(&mut self, call: Node<'t>) {
        if self.text_of(call, "function") == Some("require") {
            self.is_module = true;
        }
        let Some(arguments) = call.child_by_field_name("arguments") else {
            return;
        };
        let mut cursor = arguments.walk();
        for (i, argument) in arguments
            .named_children(&mut cursor)
            .filter(|argument| argument.kind() != "comment")
            .enumerate()
        {
            self.add_context(argument, From::Argument(call, i), Rc::new([]));
        }
    }

    fn add_context(&mut self, value: Node<'t>, from: From<'t>, keys: Rc<[String]>) {
        let value = unwrap_expr(value);
        if is_callable_expr(value) || matches!(value.kind(), "object" | "array") {
            self.contexts.insert(value.id(), Context { from, keys });
        }
    }

    /// What is said of an object is said of what it holds.
    fn hand_context(&mut self, object: Node<'t>) {
        let Some(Context { from, keys }) = self.contexts.get(&object.id()).cloned() else {
            return;
        };
        if keys.len() >= 8 {
            return;
        }
        let mut cursor = object.walk();
        for member in object.named_children(&mut cursor) {
            let (key, value) = match member.kind() {
                "pair" => ("key", member.child_by_field_name("value")),
                "method_definition" => ("name", Some(member)),
                _ if object.kind() == "array" => ("", Some(member)),
                _ => continue,
            };
            let key = self.member_name(member.child_by_field_name(key));
            let key = key.filter(|key| !key.contains('#')).unwrap_or("[]");
            let Some(value) = value else { continue };
            let keys: Rc<[String]> = keys.iter().cloned().chain([key.to_string()]).collect();
            if value.kind() == "method_definition" {
                self.contexts.insert(value.id(), Context { from, keys });
            } else {
                self.add_context(value, from, keys);
            }
        }
    }

    /// `walk#0` is the type of the first parameter of `walk`, to know what the functions and the
    /// objects that it is given receive.
    fn add_param_types(&mut self, function: Node<'t>, path: &str) {
        for (i, param) in params_of(function).into_iter().enumerate() {
            let ty = param.child_by_field_name("type");
            let inside = ty.and_then(|ty| ty.named_child(0));
            let is_named = inside.is_some_and(|ty| {
                !matches!(
                    ty.kind(),
                    "predefined_type" | "literal_type" | "array_type" | "tuple_type"
                )
            });
            if let Some(ty) = ty.filter(|_| is_named) {
                self.add_fact(format!("{path}#{i}"), Source::Type(ty));
            }
        }
    }

    /// See `ExtractedFile::types`. To call last: it describes the objects that were met.
    pub fn describe_types(&mut self) -> Vec<(String, String)> {
        self.writes_facts = true;
        let mut found: HashMap<String, (String, Trust)> = HashMap::new();
        let mut modules: Vec<String> = Vec::new();
        // What the constructor gives first, and other methods change.
        let mut changed: HashSet<String> = HashSet::new();
        for fact in std::mem::take(&mut self.facts) {
            let budget = Cell::new(EVAL_BUDGET);
            let owner = match (fact.name.strip_prefix("<this>"), &fact.source) {
                // `<this>120::cache`: what `this` is there.
                (Some(place), _) => {
                    let (at, member) = place.split_once("::").unwrap_or((place, ""));
                    let at = at.parse().unwrap_or(0);
                    let mut this = self.name("this", at, &budget);
                    if this.ends_with('>') {
                        // `@Motion<$T0>`
                        this.truncate(this.find('<').unwrap_or(0));
                    }
                    Some((this, member))
                }
                (_, Source::Member(owner, _)) => {
                    Some((self.value(*owner, &budget), fact.name.as_str()))
                }
                _ => None,
            };
            let name = match owner {
                Some((owner, member)) => {
                    let owner = owner
                        .strip_prefix('@')
                        .map(|owner| owner.replace('/', "::"));
                    // A declaration, and not what a call gives.
                    match owner.filter(|owner| !owner.contains(['(', '<', '#', '"', '['])) {
                        Some(owner) => join(&owner, member),
                        None => continue,
                    }
                }
                None if fact.name.starts_with('<') => continue,
                None => fact.name,
            };
            let ty = match fact.source {
                Source::Text(text) if name == "^*" => {
                    modules.push(text);
                    continue;
                }
                Source::Text(text) => text,
                Source::Type(ty) => self.ty(ty, &budget),
                Source::Value(value) | Source::Member(_, value) => self.value(value, &budget),
                Source::Return(function) => match self.returned(function, &budget) {
                    ty if ty == UNKNOWN => continue,
                    ty => ty,
                },
                Source::Variable(variable) => self.variable(variable, &budget),
            };
            let ty = short(ty);
            let trust = fact.trust;
            match found.get_mut(&name) {
                Some((other, known)) => {
                    // `this.cache = null;` says nothing.
                    if ty == NULL {
                        continue;
                    }
                    if other != NULL && *other != ty && trust.min(*known) == Trust::Assigned {
                        changed.insert(name);
                    }
                    if trust < *known && other != NULL {
                        continue;
                    }
                    if trust > *known || other == NULL {
                        *other = ty;
                    } else if *other != ty {
                        *other = short(union(vec![std::mem::take(other), ty]));
                    }
                    *known = trust;
                }
                None => {
                    found.insert(name, (ty, trust));
                }
            }
        }
        for (name, (ty, trust)) in &mut found {
            if ty == NULL && !name.ends_with("()") {
                *ty = UNKNOWN.to_string();
            } else if *trust == Trust::Initial && *ty != UNKNOWN && changed.contains(name) {
                *ty = format!("%=<{ty}>");
            }
        }
        self.describe_objects(&mut found);
        if !modules.is_empty() {
            modules.sort();
            modules.dedup();
            found.insert("^*".to_string(), (modules.join("|"), Trust::Declared));
        }
        if self.has_errors {
            found.insert("!".to_string(), (UNKNOWN.to_string(), Trust::Declared));
        }
        if !self.is_module {
            // What it declares can be used by every file.
            found.insert("*".to_string(), ("%script".to_string(), Trust::Declared));
        }
        let mut types: Vec<(String, String)> = found
            .into_iter()
            .map(|(name, (ty, _))| (name, ty))
            .collect();
        types.sort();
        types
    }

    fn describe_objects(&self, found: &mut HashMap<String, (String, Trust)>) {
        let mut next = 0;
        loop {
            let Some(object) = self.objects.borrow().get(next).copied() else {
                return;
            };
            let path = format!("{{{next}}}");
            next += 1;
            let mut bases = Vec::new();
            let mut cursor = object.walk();
            for member in object.named_children(&mut cursor).take(MAX_MEMBERS) {
                let budget = Cell::new(EVAL_BUDGET);
                let field = |name: &str| member.child_by_field_name(name);
                let (name, ty) = match member.kind() {
                    "comment" => continue,
                    "shorthand_property_identifier" => {
                        let name = self.text(member);
                        (Some(name), self.name(name, member.start_byte(), &budget))
                    }
                    "pair" => {
                        let ty = field("value").map(|value| self.value(value, &budget));
                        (self.member_name(field("key")), ty.unwrap_or_default())
                    }
                    "method_definition" | "method_signature" => {
                        let returned = self.returned(member, &budget);
                        let mut cursor = member.walk();
                        let mut words = member.children(&mut cursor).map(|child| child.kind());
                        let is_getter = words
                            .next()
                            .is_some_and(|kind| matches!(kind, "get" | "set"));
                        let ty = if is_getter {
                            returned
                        } else {
                            format!("%fn<{returned}>")
                        };
                        (self.member_name(field("name")), ty)
                    }
                    "property_signature" => {
                        let ty = field("type").map(|ty| self.ty(ty, &budget));
                        let ty = ty.unwrap_or_else(|| UNKNOWN.to_string());
                        (self.member_name(field("name")), ty)
                    }
                    "index_signature" => {
                        let ty = field("type").map(|ty| self.ty(ty, &budget));
                        (Some("[]"), ty.unwrap_or_default())
                    }
                    "spread_element" => {
                        let base = member.named_child(0);
                        bases.extend(base.map(|base| self.value(base, &budget)));
                        continue;
                    }
                    _ => (None, String::new()),
                };
                match name {
                    Some(name) => {
                        let ty = short(ty);
                        found.insert(format!("{path}::{name}"), (ty, Trust::Declared));
                    }
                    // `[key]: value`
                    None => bases.push(UNKNOWN.to_string()),
                }
            }
            if !bases.is_empty() {
                found.insert(format!("{path}::^"), (both(bases), Trust::Declared));
            }
        }
    }

    /// Path of an object without a name.
    fn object(&self, node: Node<'t>) -> String {
        if let Some(place) = self.object_places.borrow().get(&node.id()) {
            return format!("@{{{place}}}");
        }
        let mut objects = self.objects.borrow_mut();
        if objects.len() >= MAX_OBJECTS {
            return UNKNOWN.to_string();
        }
        self.object_places
            .borrow_mut()
            .insert(node.id(), objects.len());
        objects.push(node);
        format!("@{{{}}}", objects.len() - 1)
    }

    fn variable(&self, variable: usize, budget: &Cell<u32>) -> String {
        if !spend(budget) {
            return UNKNOWN.to_string();
        }
        let Some(variable) = self.variables.get(variable) else {
            return UNKNOWN.to_string();
        };
        let from_steps = |ty: String| {
            variable
                .steps
                .iter()
                .fold(ty, |ty, step| then(&ty, step.as_str()))
        };
        if let Some(ty) = variable.ty {
            return from_steps(self.ty(ty, budget));
        }
        if let Some(doc) = &variable.doc
            && let Some(ty) = self.documented(doc, budget)
        {
            return from_steps(ty);
        }
        if let Some((context, param)) = &variable.callback {
            return from_steps(self.given(context, *param, budget));
        }
        // The value of a parameter is only used when it is missing: another function or another
        // object may be given.
        let value = variable.value.filter(|value| {
            let is_typical = matches!(value.kind(), "new_expression" | "string" | "number");
            is_typical || !variable.is_parameter
        });
        let mut ty = match value {
            Some(value) => self.value(value, budget),
            None if variable.is_parameter => return UNKNOWN.to_string(),
            None => NULL.to_string(),
        };
        if ty == NULL && variable.steps.is_empty() {
            let assigned = variable.assigned.iter().take(16);
            ty = union(assigned.map(|value| self.value(*value, budget)).collect());
        }
        from_steps(ty)
    }

    /// Parameter `param` of a function, from the place where it is given.
    fn given(&self, context: &Context<'t>, param: usize, budget: &Cell<u32>) -> String {
        let ty = match context.from {
            From::Argument(call, argument) => {
                let is_new = call.kind() == "new_expression";
                let field = if is_new { "constructor" } else { "function" };
                let callee = match call.child_by_field_name(field) {
                    Some(function) => self.value(function, budget),
                    None => return UNKNOWN.to_string(),
                };
                if callee == UNKNOWN || callee == NULL || callee.ends_with([')', '>', ']', '"']) {
                    return UNKNOWN.to_string();
                }
                let generics = call
                    .child_by_field_name("type_arguments")
                    .map_or(String::new(), |generics| self.arguments(generics, budget));
                let callee = if is_new {
                    format!("{callee}{generics}::constructor#{argument}")
                } else {
                    format!("{callee}#{argument}")
                };
                let generics = if is_new { "" } else { generics.as_str() };
                if context.keys.is_empty() {
                    return format!("{callee}.{param}{generics}");
                }
                format!("{callee}{generics}")
            }
            From::Type(ty) => self.ty(ty, budget),
        };
        let ty = context.keys.iter().fold(ty, |ty, key| then(&ty, key));
        then(&ty, &format!("#.{param}"))
    }

    /// Type given by a comment: `node`, or `node/name` for a parameter.
    fn documented(&self, doc: &str, budget: &Cell<u32>) -> Option<String> {
        let (node, param) = match doc.split_once('/') {
            Some((node, param)) => (node, Some(param)),
            None => (doc, None),
        };
        let comment = self.comments.get(&node.parse().ok()?)?;
        let read = js_doc::read(self.text(*comment), &|name| {
            self.commented_name(name, comment.start_byte(), budget)
        });
        match param {
            Some(param) => {
                let mut params = read.params.into_iter();
                params.find(|(name, _)| name == param).map(|(_, ty)| ty)
            }
            None => read.ty,
        }
    }

    /// What a call of this function gives.
    fn returned(&self, function: Node<'t>, budget: &Cell<u32>) -> String {
        if let Some(ty) = function.child_by_field_name("return_type") {
            return match ty.kind() {
                "type_predicate_annotation" | "asserts_annotation" => NUMBER.to_string(),
                _ => self.ty(ty, budget),
            };
        }
        if let Some(ty) = self.doc(function, budget).returns {
            return ty;
        }
        let Some(body) = function.child_by_field_name("body") else {
            return UNKNOWN.to_string();
        };
        let mut cursor = function.walk();
        let mut words = function
            .children(&mut cursor)
            .map(|child| child.kind())
            .take_while(|kind| *kind != "formal_parameters")
            .collect::<Vec<_>>();
        words.push(function.kind());
        if words
            .iter()
            .any(|kind| *kind == "*" || kind.starts_with("generator"))
        {
            return UNKNOWN.to_string();
        }
        let ty = if body.kind() != "statement_block" {
            self.value(body, budget)
        } else {
            match self.returns.get(&function.id()) {
                Some(values) if values.len() <= 16 => union(
                    values
                        .iter()
                        .map(|value| self.value(*value, budget))
                        .collect(),
                ),
                Some(_) => UNKNOWN.to_string(),
                None => NULL.to_string(),
            }
        };
        if words.contains(&"async") {
            return format!("%Promise<{ty}>");
        }
        ty
    }

    /// What a name alone means at `pos`.
    fn name(&self, name: &str, pos: usize, budget: &Cell<u32>) -> String {
        match self.decls.get(name, pos) {
            Some(def) => self.def(def, budget),
            None if name == "undefined" => NULL.to_string(),
            None => self.free_name(name, pos),
        }
    }

    /// A name that is not declared in a function.
    fn free_name(&self, name: &str, pos: usize) -> String {
        match self.decls.get(NAMESPACE, pos) {
            Some(Def::Text(namespace)) => format!("@{namespace}/{name}"),
            _ => format!("@{name}"),
        }
    }

    fn def(&self, def: &Def<'t>, budget: &Cell<u32>) -> String {
        match def {
            Def::Text(text) => text.clone(),
            Def::Variable(variable) => self.variable(*variable, budget),
            Def::Alias(ty) => self.ty(*ty, budget),
            Def::TypeParam(param, Some(constraint)) if !self.writes_facts => {
                match self.ty(*constraint, budget) {
                    ty if ty == UNKNOWN => param.clone(),
                    ty => format!("%?<{param},{ty}>"),
                }
            }
            Def::TypeParam(param, _) => param.clone(),
            Def::Class(path, params) => {
                let mut cursor = params.walk();
                let params: Vec<String> = params
                    .named_children(&mut cursor)
                    .filter_map(|param| self.text_of(param, "name"))
                    .map(|name| self.type_name(name, params.start_byte(), budget))
                    .collect();
                format!("@{path}<{}>", params.join(","))
            }
            Def::Object(object) => self.object(*object),
            Def::Value(value) => self.value(*value, budget),
            Def::Opaque => UNKNOWN.to_string(),
        }
    }

    /// Same as `type_name`, for a comment: nothing says that the name can be used there.
    fn commented_name(&self, name: &str, pos: usize, budget: &Cell<u32>) -> String {
        let ty = self.type_name(name, pos, budget);
        let first = name.split('.').next().unwrap_or(name);
        match ty.strip_prefix('@') {
            Some(path) if !self.names.contains(first) && path.starts_with(first) => {
                format!("@~{path}")
            }
            _ => ty,
        }
    }

    /// The type called `name`, or `a.Motion`.
    fn type_name(&self, name: &str, pos: usize, budget: &Cell<u32>) -> String {
        let mut names = name.split('.');
        let first = names.next().unwrap_or(name);
        let is_type = |def: &Def| matches!(def, Def::Alias(_) | Def::TypeParam(..) | Def::Text(_));
        let ty = match self.decls.find(first, pos, is_type) {
            Some(_) if !spend(budget) => return UNKNOWN.to_string(),
            Some(def) => self.def(def, budget),
            None => self.free_name(first, pos),
        };
        names.fold(ty, |ty, name| then(&ty, name))
    }

    /// A type, as it is written.
    fn ty(&self, node: Node<'t>, budget: &Cell<u32>) -> String {
        if !spend(budget) {
            return UNKNOWN.to_string();
        }
        let inside = || match first_part(node) {
            Some(ty) => self.ty(ty, budget),
            None => UNKNOWN.to_string(),
        };
        match node.kind() {
            "type_annotation"
            | "parenthesized_type"
            | "readonly_type"
            | "optional_type"
            | "type_arguments"
            | "opting_type_annotation"
            | "omitting_type_annotation"
            | "adding_type_annotation" => inside(),
            "rest_type" => then(&inside(), "[]"),
            "predefined_type" => match self.text(node) {
                "any" | "unknown" | "object" => UNKNOWN.to_string(),
                "void" | "never" => NULL.to_string(),
                "string" => STRING.to_string(),
                _ => NUMBER.to_string(),
            },
            "literal_type" => match node.named_child(0).map(|child| child.kind()) {
                Some("null" | "undefined") => NULL.to_string(),
                Some("string") => STRING.to_string(),
                _ => NUMBER.to_string(),
            },
            "null" | "undefined" => NULL.to_string(),
            "template_literal_type" => STRING.to_string(),
            "index_type_query" | "type_predicate" => NUMBER.to_string(),
            "type_identifier" | "nested_type_identifier" | "identifier" => {
                self.type_name(self.text(node), node.start_byte(), budget)
            }
            "generic_type" => {
                let Some(name) = node.child_by_field_name("name") else {
                    return UNKNOWN.to_string();
                };
                let ty = self.ty(name, budget);
                match node.child_by_field_name("type_arguments") {
                    Some(arguments) if ty != UNKNOWN => {
                        format!("{ty}{}", self.arguments(arguments, budget))
                    }
                    _ => ty,
                }
            }
            "array_type" => format!("%Array<{}>", inside()),
            "tuple_type" => format!("%Tuple{}", self.arguments(node, budget)),
            "union_type" | "intersection_type" => {
                let mut parts = Vec::new();
                let mut pending = vec![node];
                while let Some(part) = pending.pop() {
                    if part.kind() == node.kind() {
                        let mut cursor = part.walk();
                        pending.extend(
                            part.named_children(&mut cursor)
                                .filter(|child| child.kind() != "comment"),
                        );
                    } else {
                        parts.push(self.ty(part, budget));
                    }
                }
                parts.reverse();
                match node.kind() {
                    "union_type" => union(parts),
                    _ => both(parts),
                }
            }
            "function_type" => {
                let returned = match node.child_by_field_name("return_type") {
                    Some(ty) => self.ty(ty, budget),
                    None => UNKNOWN.to_string(),
                };
                let mut parts = vec![returned];
                for param in params_of(node) {
                    let ty = param.child_by_field_name("type");
                    parts.push(ty.map_or(UNKNOWN.to_string(), |ty| self.ty(ty, budget)));
                }
                format!("%fn<{}>", parts.join(","))
            }
            "constructor_type" => UNKNOWN.to_string(),
            "object_type" => self.object(node),
            "type_query" => inside(),
            "lookup_type" => {
                let index = node.named_child(1);
                let key = index
                    .filter(|index| index.kind() == "literal_type")
                    .and_then(|index| index.named_child(0));
                match key {
                    Some(key) if key.kind() == "string" => match self.member_name(Some(key)) {
                        Some(name) => then(&inside(), name),
                        None => UNKNOWN.to_string(),
                    },
                    _ => then(&inside(), "[]"),
                }
            }
            "this_type" => self.name("this", node.start_byte(), budget),
            // `typeof import('./x').Motion`: the module, and not the promise of it.
            "member_expression" | "call_expression" => {
                let ty = self.value(node, budget);
                match ty
                    .strip_prefix("%Promise<\"")
                    .and_then(|ty| ty.split_once("\">"))
                {
                    Some((module, path)) => format!("\"{module}\"{path}"),
                    None => ty,
                }
            }
            "subscript_expression" | "this" => self.value(node, budget),
            _ => UNKNOWN.to_string(),
        }
    }

    /// `<@Motion,%string>`
    fn arguments(&self, node: Node<'t>, budget: &Cell<u32>) -> String {
        let mut cursor = node.walk();
        let mut arguments: Vec<String> = node
            .named_children(&mut cursor)
            .filter(|child| child.kind() != "comment")
            .map(|child| match child.kind() {
                // `[first: Motion]`
                "required_parameter" | "optional_parameter" => child
                    .child_by_field_name("type")
                    .map_or(UNKNOWN.to_string(), |ty| self.ty(ty, budget)),
                _ => self.ty(child, budget),
            })
            .collect();
        // The name in front is worth more than what it is given.
        while arguments.iter().map(String::len).sum::<usize>() > MAX_TYPE_CHARS / 2
            && let Some(longest) = arguments.iter_mut().max_by_key(|argument| argument.len())
            && longest != UNKNOWN
        {
            *longest = UNKNOWN.to_string();
        }
        format!("<{}>", arguments.join(","))
    }

    /// Type of the value of an expression.
    fn value(&self, node: Node<'t>, budget: &Cell<u32>) -> String {
        if !spend(budget) {
            return UNKNOWN.to_string();
        }
        let child = |name: &str| node.child_by_field_name(name);
        let value_of = |child: Option<Node<'t>>| match child {
            Some(child) => self.value(child, budget),
            None => UNKNOWN.to_string(),
        };
        match node.kind() {
            "identifier" | "shorthand_property_identifier" | "type_identifier" => {
                self.name(self.text(node), node.start_byte(), budget)
            }
            "nested_identifier" => {
                let object = value_of(child("object").or_else(|| node.named_child(0)));
                match self.member_name(child("property").or_else(|| node.named_child(1))) {
                    Some(name) => then(&object, name),
                    None => UNKNOWN.to_string(),
                }
            }
            "this" => self.name("this", node.start_byte(), budget),
            "super" => match self.name("this", node.start_byte(), budget) {
                class if class.starts_with('@') && !class.starts_with("@{") => then(&class, "^"),
                _ => UNKNOWN.to_string(),
            },
            "undefined" | "null" => NULL.to_string(),
            "string" | "template_string" => STRING.to_string(),
            "number" | "true" | "false" => NUMBER.to_string(),
            "regex" => "%RegExp".to_string(),
            "parenthesized_expression" | "satisfies_expression" => value_of(node.named_child(0)),
            "non_null_expression" => {
                // `a - b!.c` is read as `(a - b)!.c`.
                let mut inside = node.named_child(0);
                while let Some(operand) = inside
                    .filter(|n| matches!(n.kind(), "binary_expression" | "unary_expression"))
                    .and_then(|n| {
                        n.child_by_field_name("right")
                            .or(n.child_by_field_name("argument"))
                    })
                {
                    inside = Some(operand);
                }
                value_of(inside)
            }
            "as_expression" => match node.named_child(1) {
                Some(ty) => self.ty(ty, budget),
                // `as const`
                None => value_of(node.named_child(0)),
            },
            "type_assertion" => match node.named_child(0) {
                Some(ty) => self.ty(ty, budget),
                None => UNKNOWN.to_string(),
            },
            "member_expression" => {
                if self.text(node) == "module.exports" {
                    return "@^=".to_string();
                }
                let object = value_of(child("object"));
                match self.member_name(child("property")) {
                    Some("prototype" | "constructor") => object,
                    Some(name) => then(&object, name),
                    None => UNKNOWN.to_string(),
                }
            }
            "subscript_expression" => {
                let object = value_of(child("object"));
                match child("index") {
                    Some(index) if index.kind() == "string" => {
                        match self.member_name(Some(index)) {
                            Some(name) => then(&object, name),
                            None => UNKNOWN.to_string(),
                        }
                    }
                    // `pair[1]`
                    Some(index) if index.kind() == "number" => {
                        match self.text(index).parse::<u32>() {
                            Ok(place) => then(&object, &format!("#{place}")),
                            Err(_) => then(&object, "[]"),
                        }
                    }
                    _ => then(&object, "[]"),
                }
            }
            "call_expression" => self.call(node, budget),
            "new_expression" => {
                let class = value_of(child("constructor"));
                let class = match child("type_arguments") {
                    Some(arguments) if class != UNKNOWN => {
                        format!("{class}{}", self.arguments(arguments, budget))
                    }
                    _ => class,
                };
                then(&class, "new")
            }
            "await_expression" => then(&value_of(node.named_child(0)), "await"),
            "assignment_expression" => value_of(child("right")),
            "sequence_expression" => {
                value_of(node.named_child(node.named_child_count().saturating_sub(1)))
            }
            "ternary_expression" => union(vec![
                value_of(child("consequence")),
                value_of(child("alternative")),
            ]),
            "binary_expression" => match self.text_of(node, "operator") {
                Some("||" | "??") => {
                    let left = value_of(child("left"));
                    match child("right") {
                        // `options || {}`
                        Some(right) if matches!(self.text(right), "{}" | "[]") => left,
                        right => union(vec![left, value_of(right)]),
                    }
                }
                Some("&&") => value_of(child("right")),
                _ => NUMBER.to_string(),
            },
            "unary_expression" => match self.text_of(node, "operator") {
                Some("void") => NULL.to_string(),
                _ => NUMBER.to_string(),
            },
            "update_expression" | "augmented_assignment_expression" => NUMBER.to_string(),
            "array" => {
                let mut cursor = node.walk();
                let mut elements = Vec::new();
                let mut has_list = false;
                for element in node.named_children(&mut cursor).take(MAX_ELEMENTS) {
                    let ty = match element.kind() {
                        "comment" => continue,
                        "spread_element" => {
                            has_list = true;
                            then(&value_of(element.named_child(0)), "[]")
                        }
                        _ => self.value(element, budget),
                    };
                    elements.push(ty);
                }
                let is_pair = !has_list
                    && node.named_child_count() <= MAX_ELEMENTS
                    && elements.iter().any(|element| *element != elements[0]);
                if elements.is_empty() {
                    "%Array".to_string()
                } else if is_pair {
                    format!("%Tuple<{}>", elements.join(","))
                } else {
                    format!("%Array<{}>", union(elements))
                }
            }
            "object" => self.object(node),
            "arrow_function" | "function_expression" | "generator_function" => {
                format!("%fn<{}>", self.returned(node, budget))
            }
            "class_heritage" | "extends_type_clause" => self.bases(node, budget),
            _ => UNKNOWN.to_string(),
        }
    }

    fn bases(&self, node: Node<'t>, budget: &Cell<u32>) -> String {
        let mut cursor = node.walk();
        let mut bases = Vec::new();
        for child in node.named_children(&mut cursor) {
            match child.kind() {
                "implements_clause" | "comment" => {}
                "extends_clause" => {
                    let value = child.child_by_field_name("value");
                    let base = value.map_or(UNKNOWN.to_string(), |value| self.value(value, budget));
                    bases.push(match child.child_by_field_name("type_arguments") {
                        Some(arguments) if base != UNKNOWN => {
                            format!("{base}{}", self.arguments(arguments, budget))
                        }
                        _ => base,
                    });
                }
                _ if node.kind() == "extends_type_clause" => bases.push(self.ty(child, budget)),
                _ => bases.push(self.value(child, budget)),
            }
        }
        both(bases)
    }

    fn call(&self, node: Node<'t>, budget: &Cell<u32>) -> String {
        let Some(function) = node.child_by_field_name("function") else {
            return UNKNOWN.to_string();
        };
        let arguments = node.child_by_field_name("arguments");
        let argument = |i: usize| {
            arguments
                .filter(|arguments| arguments.kind() == "arguments")
                .and_then(|arguments| arguments.named_child(i))
        };
        let value_of = |i: usize| match argument(i) {
            Some(value) => self.value(value, budget),
            None => UNKNOWN.to_string(),
        };
        let text = self.text(function);
        if matches!(text, "require" | "import") {
            return match argument(0).filter(|module| module.kind() == "string") {
                Some(module) if text == "require" => self.module(module),
                Some(module) => format!("%Promise<{}>", self.module(module)),
                None => UNKNOWN.to_string(),
            };
        }
        match text {
            "Object.values" => return format!("%Array<{}>", then(&value_of(0), "[]")),
            "Object.entries" => {
                let value = then(&value_of(0), "[]");
                return format!("%Array<%Tuple<{STRING},{value}>>");
            }
            "Object.keys" | "Object.getOwnPropertyNames" => {
                return format!("%Array<{STRING}>");
            }
            "Object.freeze" | "Object.seal" | "Object.assign" | "structuredClone" => {
                return value_of(0);
            }
            "Array.from" | "Array.of" if argument(1).is_none() => {
                let element = match text {
                    "Array.of" => value_of(0),
                    _ => then(&value_of(0), "[]"),
                };
                return format!("%Array<{element}>");
            }
            "Promise.resolve" => {
                return format!("%Promise<{}>", then(&value_of(0), "await"));
            }
            "Promise.all" => return format!("%Promise<{}>", then(&value_of(0), "#await")),
            "Array.from" | "JSON.parse" | "Object.create" | "Object.fromEntries"
            | "Reflect.construct" | "Promise.race" | "Promise.any" | "Reflect.get" => {
                return UNKNOWN.to_string();
            }
            _ => {}
        }
        let callee = self.value(function, budget);
        if callee == UNKNOWN || callee == NULL {
            return UNKNOWN.to_string();
        }
        let generics = node
            .child_by_field_name("type_arguments")
            .map_or(String::new(), |generics| self.arguments(generics, budget));
        let takes_values = arguments.is_some_and(|arguments| {
            let mut cursor = arguments.walk();
            arguments.named_children(&mut cursor).any(|argument| {
                !matches!(
                    argument.kind(),
                    "string"
                        | "number"
                        | "true"
                        | "false"
                        | "null"
                        | "undefined"
                        | "regex"
                        | "string_fragment"
                        | "comment"
                )
            })
        });
        let mark = if takes_values { "(?)" } else { "()" };
        if callee.ends_with([')', '>', ']', '"']) {
            format!("{callee}::!{mark}")
        } else {
            format!("{callee}{generics}{mark}")
        }
    }

    /// `ExtractedEdge::receiver` of a call, of a `new` or of an element.
    pub fn callee_receiver(&self, callee: Node<'t>) -> String {
        let budget = Cell::new(EVAL_BUDGET);
        let callee = unwrap_expr(callee);
        let object = match callee.kind() {
            "member_expression" => callee.child_by_field_name("object"),
            "nested_identifier" => callee
                .child_by_field_name("object")
                .or_else(|| callee.named_child(0)),
            _ => {
                return match short(self.value(callee, &budget)) {
                    ty if ty == UNKNOWN || ty == NULL => UNKNOWN.to_string(),
                    ty => format!("={ty}"),
                };
            }
        };
        let is_super = object.is_some_and(|object| object.kind() == "super");
        let ty = object.map_or(UNKNOWN.to_string(), |object| self.value(object, &budget));
        match short(ty) {
            // A variable whose values were not all seen.
            ty if ty == UNKNOWN || ty == NULL => UNKNOWN.to_string(),
            // The method of the base class, even when it is defined again.
            ty if is_super => ty + "::",
            ty => ty,
        }
    }
}

/// `step` reached from a type.
fn then(ty: &str, step: &str) -> String {
    match ty {
        _ if ty == UNKNOWN || step == UNKNOWN || ty == NULL => UNKNOWN.to_string(),
        NUMBER | STRING => ty.to_string(),
        // `@ns/` alone is a scope.
        _ => format!("{ty}::{step}"),
    }
}

/// One of these types: `null` does not count.
pub fn union(parts: Vec<String>) -> String {
    let mut kept: Vec<String> = Vec::new();
    for part in parts {
        if part == UNKNOWN {
            return part;
        }
        if part != NULL && !kept.contains(&part) {
            kept.push(part);
        }
    }
    match kept.len() {
        0 => NULL.to_string(),
        1 => kept.remove(0),
        _ => format!("%|<{}>", kept.join(",")),
    }
}

/// All of these types at once.
fn both(mut parts: Vec<String>) -> String {
    parts.retain(|part| part != NULL);
    match parts.len() {
        0 => UNKNOWN.to_string(),
        1 => parts.remove(0),
        _ => format!("%&<{}>", parts.join(",")),
    }
}

fn short(ty: String) -> String {
    if ty.is_empty() || ty.len() > MAX_TYPE_CHARS {
        UNKNOWN.to_string()
    } else {
        ty
    }
}

fn this_of<'t>(class: Node<'t>, path: &str) -> Def<'t> {
    match class.child_by_field_name("type_parameters") {
        Some(params) => Def::Class(path.to_string(), params),
        None => Def::Text(format!("@{path}")),
    }
}

/// Declared in `declare global { ... }`.
fn is_global(node: Node<'_>) -> bool {
    let block = node.parent().filter(|n| n.kind() == "statement_block");
    block
        .and_then(|block| block.parent())
        .is_some_and(|parent| parent.kind() == "ambient_declaration")
}

fn params_of(function: Node<'_>) -> Vec<Node<'_>> {
    params_with_this(function)
        .filter(|param| !is_this(param))
        .collect()
}

fn params_with_this(function: Node<'_>) -> impl Iterator<Item = Node<'_>> {
    let mut found = Vec::new();
    if let Some(param) = function.child_by_field_name("parameter") {
        found.push(param);
    } else if let Some(params) = function.child_by_field_name("parameters") {
        let mut cursor = params.walk();
        let params = params.named_children(&mut cursor);
        found.extend(params.filter(|param| param.kind() != "comment"));
    }
    found.into_iter()
}

/// `function go(this: Motion, at: number)`
fn is_this(param: &Node<'_>) -> bool {
    let pattern = param.child_by_field_name("pattern");
    pattern.is_some_and(|pattern| pattern.kind() == "this")
}

fn first_part(node: Node<'_>) -> Option<Node<'_>> {
    let mut cursor = node.walk();
    node.named_children(&mut cursor)
        .find(|child| child.kind() != "comment")
}

fn starts_uppercase(name: &str) -> bool {
    name.starts_with(|c: char| c.is_uppercase())
}

fn spend(budget: &Cell<u32>) -> bool {
    let left = budget.get();
    budget.set(left.saturating_sub(1));
    left > 0
}

#[cfg(test)]
mod tests {
    use tree_sitter::Parser;

    use super::*;

    /// Types of the declarations of a TypeScript file.
    fn types(source: &str) -> HashMap<String, String> {
        let mut parser = Parser::new();
        parser
            .set_language(&tree_sitter_typescript::LANGUAGE_TYPESCRIPT.into())
            .unwrap();
        let tree = parser.parse(source, None).unwrap();
        let mut scopes = JsScopes::collect(tree.root_node(), source);
        scopes.describe_types().into_iter().collect()
    }

    #[test]
    fn declarations_are_described() {
        let types = types(
            "import a, { b as c } from './a.js';
import * as d from 'd';
export { c as e };
export * from './f';
export default class Motion<T> extends a.Base<T> implements I {
    cache = new Map<string, Motion<T>>();
    #run?: () => c | null;
    list: readonly T[];
    constructor(private e: c[], f: number) { this.g = f; }
    get size() { return 1; }
    async load(): Promise<[Motion<T>, c]> {}
    static make<U>(u: U) { return { u, at() { return new Motion<U>(); }, ...a }; }
}
interface I extends d.J { [key: string]: Motion<c>; go(): this }
type Alias<K> = K extends string ? c : I;
type Both = I & { h: Alias<c> };
namespace n.m { export const k = new c(); export function l() { return k; } }
let later; later = a.make(1)?.x!;
function go(x, y = new c()) { if (x) return y; return null; }
const { p: { q }, r: [, s] } = go(1);
Motion.prototype.t = function () { return this.g; };
enum Color { Red }
",
        );
        let ty = |name: &str| types.get(name).map(String::as_str);
        for (name, expected) in [
            ("a", "\"./a.js\"::default"),
            ("c", "\"./a.js\"::b"),
            ("d", "\"d\""),
            ("^e", "=@c"),
            ("^*", "\"./f\""),
            ("^default", "=@Motion"),
            ("Motion::^", "@a::Base<$T0>"),
            ("Motion::cache", "@Map<%string,@Motion<$T0>>::new"),
            ("Motion::#run", "%fn<@c>"),
            ("Motion::list", "%Array<$T0>"),
            ("Motion::e", "%Array<@c>"),
            ("Motion::g", "%number"),
            ("Motion::size", "%number"),
            ("Motion::load()", "@Promise<%Tuple<@Motion<$T0>,@c>>"),
            ("I::^", "@d::J"),
            ("I::[]", "@Motion<@c>"),
            ("I::go()", "@I"),
            ("n.m::l()", "@n.m/k"),
            ("later", "@a::make()::x"),
            ("go()", "@c::new"),
            ("q", "@go()::p::q"),
            ("s", "@go()::r::#1"),
            ("Motion::t", "%fn<@Motion::g>"),
            ("missing", ""),
        ] {
            assert_eq!(ty(name).unwrap_or(""), expected, "{name}");
        }
        assert!(!types.contains_key("*") && !types.contains_key("!"));
        let made = ty("Motion::make()").unwrap();
        let made = made.trim_start_matches('@');
        assert_eq!(ty(&format!("{made}::at")), Some("%fn<@Motion<$F0>::new>"));
        assert_eq!(ty(&format!("{made}::u")), Some("$F0"));
        assert_eq!(ty(&format!("{made}::^")), Some("@a"));
    }

    #[test]
    fn files_that_are_not_modules_or_not_whole_are_marked() {
        assert_eq!(
            types("var a = 1;").get("*").map(String::as_str),
            Some("%script")
        );
        assert!(!types("const a = require('a');").contains_key("*"));
        assert!(!types("module.exports = 1;").contains_key("*"));
        assert!(types("class { { (").contains_key("!"));
        assert_eq!(
            types("function a() {} a = b;").get("a").map(String::as_str),
            Some("=?")
        );
    }
}
