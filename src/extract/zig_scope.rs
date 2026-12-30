//! What each name of a Zig file refers to, to tell `motion.at()` from `lib.at()`.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use tree_sitter::Node;

use super::receiver::{Decls, Expr, Known, is_generic, join};
use super::zig::{
    find_returned_container, first_string_arg, is_container_node, is_local_zig_import, node_text,
    nth_arg_expr, parse_builtin_name, zig_import_stem,
};

/// Declares, in each container, the type that `@This()` gives there.
const THIS: &str = "@This";
/// Nodes examined to understand one expression.
const EVAL_BUDGET: u32 = 64;

#[derive(Clone)]
enum Def<'t> {
    /// `struct`, `enum`... with its qualified name (empty for the file itself).
    Container(String),
    /// Function, with the qualified name of its container (empty at the top level).
    Function(String),
    Value {
        ty: Option<Node<'t>>,
        init: Option<Node<'t>>,
        /// Qualified name, except for a variable of a function.
        path: Option<String>,
    },
    /// `|x|`: element or payload of the given expression.
    Capture(Node<'t>),
    /// `comptime T: type`.
    TypeParam,
    Opaque,
}

pub struct ZigScopes<'t, 's> {
    source: &'s str,
    decls: Decls<Def<'t>>,
    /// Container -> position from which its declarations are visible.
    containers: HashMap<String, usize>,
    /// Declarations whose type is given by an expression, to be described in `types`.
    typed: Vec<(String, Node<'t>)>,
    /// See `ExtractedFile::types`.
    pub types: Vec<(String, String)>,
}

/// Where a node stands while the tree is walked.
#[derive(Clone)]
struct Place {
    container: Rc<str>,
    /// Range in which the declarations of the container are visible.
    from: usize,
    to: usize,
    in_function: bool,
    /// Inside a container that has no name of its own: a struct local to a function...
    is_anonymous: bool,
}

impl Place {
    /// Qualified name of what is declared here, when it can be reached from elsewhere.
    fn path(&self, name: &str) -> Option<String> {
        (!self.in_function && !self.is_anonymous).then(|| join(&self.container, name))
    }
}

/// Callee name and receiver, as stored in `ExtractedEdge`.
pub type Callee = (String, Option<String>);

impl<'t, 's> ZigScopes<'t, 's> {
    pub fn collect(root: Node<'t>, source: &'s str) -> Self {
        let mut scopes = Self {
            source,
            decls: Decls::new(),
            containers: HashMap::from([(String::new(), 0)]),
            typed: Vec::new(),
            types: Vec::new(),
        };
        scopes
            .decls
            .add(THIS, 0, source.len() + 1, Def::Container(String::new()));

        // Containers met through the declaration that names them.
        let mut named: HashMap<usize, String> = HashMap::new();
        // Enclosing functions, and whether they return a type.
        let mut functions: Vec<(String, bool)> = Vec::new();
        let mut levels = vec![Place {
            container: Rc::from(""),
            from: 0,
            to: source.len() + 1,
            in_function: false,
            is_anonymous: false,
        }];
        let mut tree = root.walk();
        while let Some(place) = levels.last().cloned() {
            let node = tree.node();
            let mut inner = place.clone();
            // Most nodes are leaves, that declare nothing.
            let kind = if node.child_count() == 0 {
                ""
            } else {
                node.kind()
            };
            match kind {
                "variable_declaration" => {
                    scopes.add_variable(node, &place, &mut named);
                }
                "function_declaration" => {
                    let name = scopes.field(node, "name").unwrap_or("");
                    let owner = Def::Function(place.container.to_string());
                    scopes.decls.add(name, place.from, place.to, owner);
                    let returned = node.child_by_field_name("type");
                    let makes_type = returned.and_then(|ty| scopes.text(ty)) == Some("type");
                    let path = join(&place.container, name);
                    if let Some(returned) = returned
                        && !makes_type
                        && let Some(path) = place.path(name)
                    {
                        scopes.typed.push((format!("{path}()"), returned));
                    }
                    functions.push((path, makes_type));
                    scopes.add_parameters(node);
                    inner.in_function = true;
                    inner.from = node.start_byte();
                    inner.to = node.end_byte();
                }
                "test_declaration" | "comptime_declaration" | "block" => {
                    inner.in_function |= node.kind() != "comptime_declaration";
                    if inner.in_function {
                        inner.from = node.start_byte();
                        inner.to = node.end_byte();
                    }
                }
                "return_expression" => {
                    if place.is_anonymous {
                        // Neither the function nor its type can be reached from elsewhere.
                    } else if let Some(container) = find_returned_container(node)
                        && let Some((function, _)) = functions.last()
                    {
                        named.insert(container.id(), function.clone());
                        scopes
                            .types
                            .push((format!("{function}()"), format!("@{function}")));
                    } else if let Some((function, true)) = functions.last()
                        && let Some(returned) = node.named_child(0)
                    {
                        scopes.typed.push((format!("{function}()"), returned));
                    }
                }
                kind if is_container_node(kind) => {
                    inner.from = node.start_byte();
                    inner.to = node.end_byte();
                    let def = match named.remove(&node.id()) {
                        Some(path) => {
                            inner.container = Rc::from(path.as_str());
                            inner.is_anonymous = false;
                            scopes.containers.insert(path.clone(), node.start_byte());
                            if kind == "enum_declaration" {
                                scopes
                                    .types
                                    .push((format!("{path}::*"), format!("@{path}")));
                            }
                            Def::Container(path)
                        }
                        None => {
                            inner.is_anonymous = true;
                            Def::Opaque
                        }
                    };
                    inner.in_function = false;
                    scopes.decls.add(THIS, inner.from, inner.to, def);
                }
                "container_field" => {
                    if let Some(name) = scopes.field(node, "name")
                        && let Some(ty) = node.child_by_field_name("type")
                        && let Some(path) = place.path(name)
                    {
                        scopes.typed.push((path, ty));
                    }
                }
                "if_statement" | "if_expression" | "while_statement" | "while_expression"
                | "for_statement" | "for_expression" | "else_clause" | "catch_expression"
                | "switch_case" => scopes.add_captures(node),
                _ => {}
            }

            if tree.goto_first_child() {
                levels.push(inner);
                continue;
            }
            loop {
                if tree.node().kind() == "function_declaration" {
                    functions.pop();
                }
                if tree.goto_next_sibling() {
                    break;
                }
                levels.pop();
                if !tree.goto_parent() {
                    break;
                }
            }
        }
        scopes.decls.sort();
        for (name, node) in std::mem::take(&mut scopes.typed) {
            if let Some(ty) = scopes.eval(node, &mut EVAL_BUDGET.clone()).describe()
                && ty[1..] != name
            {
                scopes.types.push((name, ty));
            }
        }
        if source.contains("root_source_file") {
            scopes.collect_modules(root);
        }
        scopes.keep_consistent_types();
        scopes
    }

    fn text(&self, node: Node) -> Option<&'s str> {
        node_text(node, self.source).map(str::trim)
    }

    fn field(&self, node: Node, name: &str) -> Option<&'s str> {
        self.text(node.child_by_field_name(name)?)
    }

    /// Forgets the declarations that were given several types.
    fn keep_consistent_types(&mut self) {
        self.types.sort();
        self.types.dedup();
        let mut seen: HashSet<&str> = HashSet::new();
        let twice: HashSet<String> = self
            .types
            .iter()
            .filter(|(name, _)| !seen.insert(name))
            .map(|(name, _)| name.clone())
            .collect();
        self.types.retain(|(name, _)| !twice.contains(name));
    }

    fn add_variable(&mut self, node: Node<'t>, place: &Place, named: &mut HashMap<usize, String>) {
        let mut names: Vec<&str> = Vec::new();
        let mut ty = None;
        let mut init = None;
        let mut after_equal = false;
        let mut cursor = node.walk();
        if cursor.goto_first_child() {
            loop {
                let child = cursor.node();
                match (cursor.field_name(), child.kind()) {
                    (Some("type"), _) => ty = Some(child),
                    (_, "=") => after_equal = true,
                    (_, "identifier") if !after_equal => names.extend(self.text(child)),
                    (_, kind) if after_equal && child.is_named() && kind != "comment" => {
                        init = init.or(Some(child));
                    }
                    _ => {}
                }
                if !cursor.goto_next_sibling() {
                    break;
                }
            }
        }
        // Not visible before its own end in a function, visible everywhere in a container.
        let from = if place.in_function {
            node.end_byte()
        } else {
            place.from
        };
        for name in &names {
            let def = match init {
                _ if names.len() > 1 => Def::Opaque,
                Some(init) if is_container_node(init.kind()) => match place.path(name) {
                    Some(path) => {
                        named.insert(init.id(), path.clone());
                        Def::Container(path)
                    }
                    None => Def::Opaque,
                },
                _ => {
                    let is_type = ty.and_then(|ty| self.text(ty)) == Some("type");
                    let path = place.path(name);
                    if let Some(path) = &path
                        && let Some(node) = ty.filter(|_| !is_type).or(init)
                    {
                        self.typed.push((path.clone(), node));
                    }
                    Def::Value { ty, init, path }
                }
            };
            self.decls.add(name, from, place.to, def);
        }
    }

    fn add_parameters(&mut self, function: Node<'t>) {
        let mut cursor = function.walk();
        let Some(params) = function
            .children(&mut cursor)
            .find(|c| c.kind() == "parameters")
        else {
            return;
        };
        let mut cursor = params.walk();
        for param in params.named_children(&mut cursor) {
            let Some(name) = self.field(param, "name") else {
                continue;
            };
            let def = match param.child_by_field_name("type") {
                Some(ty) if self.text(ty) == Some("type") => Def::TypeParam,
                Some(ty) => Def::Value {
                    ty: Some(ty),
                    init: None,
                    path: None,
                },
                None => Def::Opaque,
            };
            self.decls
                .add(name, function.start_byte(), function.end_byte(), def);
        }
    }

    /// Names of `|x, i|`, for a node that has a payload.
    fn add_captures(&mut self, node: Node<'t>) {
        let mut sources: Vec<Node<'t>> = Vec::new();
        let mut cursor = node.walk();
        let children: Vec<Node<'t>> = node.named_children(&mut cursor).collect();
        let Some(payload) = children.iter().find(|c| c.kind() == "payload") else {
            return;
        };
        match node.kind() {
            "if_statement" | "if_expression" | "while_statement" | "while_expression" => {
                sources.extend(node.child_by_field_name("condition"));
            }
            "for_statement" | "for_expression" => {
                let iterables = children.iter().take_while(|c| c.kind() != "payload");
                sources.extend(iterables.filter(|c| c.kind() != "comment"));
            }
            _ => {}
        }
        let mut cursor = payload.walk();
        let names = payload
            .named_children(&mut cursor)
            .filter(|n| n.kind() == "identifier");
        for (i, name) in names.enumerate() {
            if let Some(name) = self.text(name) {
                let def = sources
                    .get(i)
                    .map_or(Def::Opaque, |source| Def::Capture(*source));
                self.decls
                    .add(name, payload.start_byte(), node.end_byte(), def);
            }
        }
    }

    fn eval(&self, node: Node<'t>, budget: &mut u32) -> Expr {
        if *budget == 0 {
            return Expr::UNKNOWN;
        }
        *budget -= 1;
        match node.kind() {
            "identifier" => match self.text(node) {
                Some(name) => self.eval_name(name, node.start_byte(), budget),
                None => Expr::UNKNOWN,
            },
            "parenthesized_expression"
            | "try_expression"
            | "comptime_expression"
            | "dereference_expression"
            | "null_coercion_expression"
            | "catch_expression" => self.eval_child(node, false, budget),
            // Pointers, optionals and slices: only the innermost type has methods.
            "pointer_type" | "nullable_type" | "slice_type" | "array_type" => {
                self.eval_child(node, true, budget)
            }
            "error_union_type" => match node.child_by_field_name("ok") {
                Some(ok) => self.eval(ok, budget),
                None => Expr::UNKNOWN,
            },
            "unary_expression" if self.field(node, "operator") == Some("&") => {
                match node.child_by_field_name("argument") {
                    Some(argument) => self.eval(argument, budget),
                    None => Expr::UNKNOWN,
                }
            }
            "binary_expression" if self.field(node, "operator") == Some("orelse") => {
                match node.child_by_field_name("left") {
                    Some(left) => self.eval(left, budget),
                    None => Expr::UNKNOWN,
                }
            }
            "index_expression" => match node.child_by_field_name("object") {
                Some(object) => self.eval(object, budget).into_value(),
                None => Expr::UNKNOWN,
            },
            "struct_initializer" => self.eval_child(node, false, budget).into_value(),
            "builtin_function" => self.eval_builtin(node, budget),
            "field_expression" => self.eval_field(node, budget),
            "call_expression" => self.eval_call(node, budget),
            _ => Expr::UNKNOWN,
        }
    }

    fn eval_child(&self, node: Node<'t>, last: bool, budget: &mut u32) -> Expr {
        let mut cursor = node.walk();
        let mut children = node
            .named_children(&mut cursor)
            .filter(|c| c.kind() != "comment");
        let child = if last {
            children.last()
        } else {
            children.next()
        };
        child.map_or(Expr::UNKNOWN, |child| self.eval(child, budget))
    }

    fn eval_name(&self, name: &str, pos: usize, budget: &mut u32) -> Expr {
        match self.decls.get(name, pos) {
            Some(def) => self.eval_def(name, def, budget),
            None => Expr::UNKNOWN,
        }
    }

    fn eval_def(&self, name: &str, def: &Def<'t>, budget: &mut u32) -> Expr {
        match def {
            Def::Container(path) => Expr::of_type(Known::Path(path.clone())),
            Def::Function(owner) => Expr::of_type(Known::Path(join(owner, name))),
            Def::Value {
                ty: Some(ty), init, ..
            } if self.text(*ty) == Some("type") => init
                .map_or(Expr::of_type(Known::Nothing), |init| {
                    self.eval(init, budget)
                }),
            Def::Value { ty: Some(ty), .. } => self.eval(*ty, budget).into_value(),
            Def::Value {
                init: Some(init), ..
            } => self.eval(*init, budget),
            Def::Capture(source) => self.eval(*source, budget).into_value(),
            Def::TypeParam => Expr::of_type(Known::Nothing),
            Def::Value { .. } | Def::Opaque => Expr::UNKNOWN,
        }
    }

    fn eval_builtin(&self, node: Node<'t>, budget: &mut u32) -> Expr {
        let Some((name, args)) = parse_builtin_name(node, self.source) else {
            return Expr::UNKNOWN;
        };
        match name {
            "@This" => self.eval_name(THIS, node.start_byte(), budget),
            "@as" => match nth_arg_expr(args, 0) {
                Some(ty) => self.eval(ty, budget).into_value(),
                None => Expr::UNKNOWN,
            },
            "@constCast" | "@volatileCast" => match nth_arg_expr(args, 0) {
                Some(value) => self.eval(value, budget),
                None => Expr::UNKNOWN,
            },
            "@import" => match first_string_arg(args, self.source).as_deref() {
                Some("root") | None => Expr::UNKNOWN,
                Some(path) if is_local_zig_import(path) => {
                    if path.ends_with(".zig") && !path.contains("::") {
                        Expr::of_type(Known::Path(path.to_string()))
                    } else {
                        Expr::UNKNOWN
                    }
                }
                Some(package) if is_plain(package) => {
                    Expr::of_type(Known::Package(package.to_string()))
                }
                Some(_) => Expr::UNKNOWN,
            },
            "@TypeOf" | "@Type" => Expr::of_type(Known::Nothing),
            _ => Expr::UNKNOWN,
        }
    }

    fn eval_field(&self, node: Node<'t>, budget: &mut u32) -> Expr {
        let (Some(object), Some(member)) = (
            node.child_by_field_name("object"),
            self.field(node, "member"),
        ) else {
            return Expr::UNKNOWN;
        };
        if !is_plain(member) {
            return Expr::UNKNOWN;
        }
        let base = self.eval(object, budget);
        match &base.known {
            _ if !base.is_type => base.then(member, false),
            Known::Package(path) if is_std(path) => {
                if is_generic(path) {
                    base
                } else {
                    base.then(member, true)
                }
            }
            Known::Path(path) if self.containers.contains_key(path) => {
                match self.decls.member(member, self.containers[path]) {
                    Some(def) => self.eval_def(member, def, budget),
                    // `Kind.air`
                    None => base.then(member, false),
                }
            }
            // `Vec3.zero` is a value, `math.geometry` a module.
            Known::Path(path) | Known::Package(path) => {
                let owner = last_segment(path);
                let is_value =
                    starts_upper(owner) && !owner.ends_with(".zig") && !starts_upper(member);
                base.then(member, !is_value)
            }
            Known::Nothing => Expr::UNKNOWN,
        }
    }

    fn eval_call(&self, node: Node<'t>, budget: &mut u32) -> Expr {
        let Some(function) = node.child_by_field_name("function") else {
            return Expr::UNKNOWN;
        };
        let callee = match function.kind() {
            "identifier" => {
                let Some(name) = self.text(function).filter(|n| is_plain(n)) else {
                    return Expr::UNKNOWN;
                };
                match self.eval_name(name, function.start_byte(), budget) {
                    target if target.is_type => target,
                    // A variable: `callback()`.
                    _ => Expr::UNKNOWN,
                }
            }
            "field_expression" => match (
                function.child_by_field_name("object"),
                self.field(function, "member"),
            ) {
                (Some(object), Some(member)) if is_plain(member) => {
                    let base = self.eval(object, budget);
                    match &base.known {
                        // `std.ArrayList(u8).init()` makes a `std.ArrayList(u8)`.
                        Known::Package(path)
                            if base.is_type && is_std(path) && is_generic(path) =>
                        {
                            return base.into_value();
                        }
                        _ => base.then(member, false),
                    }
                }
                _ => Expr::UNKNOWN,
            },
            _ => Expr::UNKNOWN,
        };
        let path = match &callee.known {
            Known::Path(path) | Known::Package(path) => path,
            Known::Nothing => return Expr::UNKNOWN,
        };
        let makes_type = starts_upper(last_segment(path));
        if !makes_type && let Some(ty) = self.type_argument(node, budget) {
            // `allocator.create(Motion)` makes a `Motion`. Otherwise it may be of any type.
            let owner = path
                .strip_suffix("::create")
                .unwrap_or("")
                .to_ascii_lowercase();
            return if ["alloc", "gpa", "arena"]
                .iter()
                .any(|name| owner.contains(name))
            {
                ty.into_value()
            } else {
                Expr::UNKNOWN
            };
        }
        let returned = format!("{path}()");
        let known = match callee.known {
            Known::Package(_) => Known::Package(returned),
            _ => Known::Path(returned),
        };
        Expr {
            known,
            is_type: makes_type,
        }
    }

    fn type_argument(&self, call: Node<'t>, budget: &mut u32) -> Option<Expr> {
        let function = call.child_by_field_name("function");
        let mut cursor = call.walk();
        call.named_children(&mut cursor)
            .filter(|arg| Some(*arg) != function)
            .take(4)
            .map(|arg| self.eval(arg, budget))
            .find(|arg| match &arg.known {
                // `std.testing.allocator` is reached like a type but is a value.
                Known::Path(path) | Known::Package(path) if arg.is_type => {
                    starts_upper(last_segment(path))
                }
                _ => arg.is_type,
            })
    }

    /// `None` for calls into the standard library.
    pub fn callee(&self, function: Node<'t>, container: Option<&str>) -> Option<Callee> {
        match function.kind() {
            "identifier" => self.bare_callee(function, &mut EVAL_BUDGET.clone()),
            "field_expression" => self.member_callee(function, container),
            _ => None,
        }
    }

    fn bare_callee(&self, function: Node<'t>, budget: &mut u32) -> Option<Callee> {
        let name = self.text(function)?;
        match self.decls.get(name, function.start_byte()) {
            Some(Def::Function(owner)) => Some((join(owner, name), None)),
            // `const dot = math.dot;`
            Some(Def::Value {
                ty: None,
                init: Some(init),
                path,
            }) if *budget > 0 => {
                *budget -= 1;
                let target = match init.kind() {
                    "identifier" => self.bare_callee(*init, budget),
                    "field_expression" => self.member_callee(*init, None),
                    _ => Some((name.to_string(), Some("?".to_string()))),
                };
                // `const assert = std.debug.assert;`: only the alias is in the repository.
                target.or_else(|| Some((path.clone()?, None)))
            }
            _ => Some((name.to_string(), Some("?".to_string()))),
        }
    }

    fn member_callee(&self, function: Node<'t>, container: Option<&str>) -> Option<Callee> {
        let member = self.field(function, "member").filter(|m| !m.is_empty())?;
        let Some(object) = function.child_by_field_name("object") else {
            return self.callee_on(&self.expected_type(function), member);
        };
        let expr = self.eval(object, &mut EVAL_BUDGET.clone());
        if expr.known != Known::Nothing {
            return self.callee_on(&expr, member);
        }
        let owner = match object.kind() {
            "identifier" => self.text(object),
            "field_expression" => self.field(object, "member"),
            _ => None,
        };
        Some(match owner {
            // `self: anytype`
            Some("self" | "this" | "Self") if container.is_some() => {
                (format!("{}::{member}", container?), None)
            }
            // `T.init()`
            Some(ty) if starts_upper(ty) => (format!("{ty}::{member}"), Some("?".to_string())),
            _ => (member.to_string(), Some("?".to_string())),
        })
    }

    fn callee_on(&self, expr: &Expr, member: &str) -> Option<Callee> {
        let name = match &expr.known {
            Known::Package(path) if expr.is_type && is_std(path) => return None,
            // Here the path is the qualified name.
            Known::Path(path) if expr.is_type && self.containers.contains_key(path) => {
                join(path, member)
            }
            Known::Package(path) if !path.contains("::") => member.to_string(),
            Known::Path(path) | Known::Package(path) if expr.is_type => {
                let owner = last_segment(path);
                let owner = owner.strip_suffix("()").unwrap_or(owner);
                match zig_import_stem(owner) {
                    Some(stem) if owner.ends_with(".zig") => format!("{stem}::{member}"),
                    _ if starts_upper(owner) => format!("{owner}::{member}"),
                    _ => member.to_string(),
                }
            }
            _ => member.to_string(),
        };
        Some((name, Some(expr.receiver())))
    }

    /// `Motion` for the call in `const m: Motion = try .init();`.
    fn expected_type(&self, function: Node<'t>) -> Expr {
        let mut node = function.parent();
        while let Some(parent) = node {
            match parent.kind() {
                "call_expression" | "try_expression" | "catch_expression" => node = parent.parent(),
                "variable_declaration" => {
                    let Some(ty) = parent.child_by_field_name("type") else {
                        break;
                    };
                    let known = self.eval(ty, &mut EVAL_BUDGET.clone()).known;
                    if known == Known::Nothing {
                        break;
                    }
                    return Expr::of_type(known);
                }
                _ => break,
            }
        }
        Expr::UNKNOWN
    }

    /// Reads the module names of a `build.zig`: `addModule("lucid", .{ .root_source_file = ... })`,
    /// `addImport("lucid", module)` and `.{ .name = "lucid", .module = module }`.
    fn collect_modules(&mut self, root: Node<'t>) {
        let mut variables: HashMap<&str, Node<'t>> = HashMap::new();
        let mut uses: Vec<(String, Node<'t>)> = Vec::new();
        let mut stack = vec![root];
        while let Some(node) = stack.pop() {
            match node.kind() {
                "variable_declaration" => {
                    let mut cursor = node.walk();
                    let named: Vec<Node<'t>> = node.named_children(&mut cursor).collect();
                    if let (Some(name), Some(init)) = (named.first(), named.last())
                        && let Some(name) = self.text(*name)
                    {
                        variables.insert(name, *init);
                    }
                }
                "call_expression" => {
                    let method = node
                        .child_by_field_name("function")
                        .and_then(|f| self.field(f, "member"));
                    let mut cursor = node.walk();
                    let args: Vec<Node<'t>> = node.named_children(&mut cursor).skip(1).collect();
                    if matches!(method, Some("addModule" | "addImport"))
                        && let [name, module, ..] = args[..]
                        && let Some(name) = self.string(name)
                    {
                        let module = if method == Some("addModule") {
                            node
                        } else {
                            module
                        };
                        uses.push((name, module));
                    }
                }
                "initializer_list" => {
                    let assigned = |field: &str| {
                        let mut cursor = node.walk();
                        node.named_children(&mut cursor)
                            .filter(|a| a.kind() == "assignment_expression")
                            .find(|a| {
                                a.child_by_field_name("left")
                                    .and_then(|l| self.field(l, "member"))
                                    == Some(field)
                            })
                            .and_then(|a| a.child_by_field_name("right"))
                    };
                    if let (Some(name), Some(module)) = (assigned("name"), assigned("module"))
                        && let Some(name) = self.string(name)
                    {
                        uses.push((name, module));
                    }
                }
                _ => {}
            }
            let mut cursor = node.walk();
            stack.extend(node.named_children(&mut cursor));
        }
        for (name, module) in uses {
            let module = match module.kind() {
                "identifier" => self.text(module).and_then(|m| variables.get(m).copied()),
                _ => Some(module),
            };
            let ty = match module {
                Some(module) => match self.root_source_file(module) {
                    Some(file) => format!("@{file}"),
                    // `b.dependency("sdl", .{}).module("sdl")`, `translate_c.createModule()`
                    None if self.is_foreign_module(module) => continue,
                    None => "?".to_string(),
                },
                None => "?".to_string(),
            };
            if is_plain(&name) {
                self.types.push((format!("%{name}"), ty));
            }
        }
    }

    fn is_foreign_module(&self, node: Node<'t>) -> bool {
        let method = node
            .child_by_field_name("function")
            .and_then(|f| self.field(f, "member"));
        match method {
            Some("module") => true,
            Some("createModule") => node.named_child_count() == 1,
            _ => false,
        }
    }

    fn string(&self, node: Node) -> Option<String> {
        if node.kind() != "string" {
            return None;
        }
        super::zig::unquote_zig_string(self.text(node)?)
    }

    /// `src/root.zig` in `.{ .root_source_file = b.path("src/root.zig") }`.
    fn root_source_file(&self, call: Node<'t>) -> Option<String> {
        let mut stack = vec![(call, false)];
        while let Some((node, inside)) = stack.pop() {
            if inside && node.kind() == "string" {
                return self.string(node).filter(|path| is_local_zig_import(path));
            }
            let inside = inside
                || node.kind() == "assignment_expression"
                    && node
                        .child_by_field_name("left")
                        .and_then(|l| self.field(l, "member"))
                        == Some("root_source_file");
            let mut cursor = node.walk();
            stack.extend(
                node.named_children(&mut cursor)
                    .map(|child| (child, inside)),
            );
        }
        None
    }
}

fn last_segment(path: &str) -> &str {
    path.rsplit("::").next().unwrap_or(path)
}

fn starts_upper(name: &str) -> bool {
    name.starts_with(|c: char| c.is_ascii_uppercase())
}

fn is_std(package: &str) -> bool {
    matches!(package.split("::").next(), Some("std" | "builtin"))
}

/// True for a name that can be part of a receiver without being mistaken for its syntax.
fn is_plain(name: &str) -> bool {
    !name.is_empty()
        && name
            .chars()
            .all(|c| c.is_alphanumeric() || matches!(c, '_' | '-'))
}
