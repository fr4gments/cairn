//! What each name of a Rust file refers to, to tell `motion.at()` from `row.at()`.

use std::cell::Cell;
use std::collections::{HashMap, HashSet};

use tree_sitter::Node;

use super::receiver::{Decls, Known, Ty, join};
use super::rust::base_type_name;
use super::rust_std::{self, Container};

/// Nodes examined to understand one expression.
const EVAL_BUDGET: u32 = 96;
/// Imports listed in one `use` item.
const MAX_IMPORTS: usize = 512;

/// Where a variable gets its type from.
#[derive(Clone, Copy)]
enum Source<'t> {
    Type(Node<'t>),
    Value(Node<'t>),
    /// What a pattern takes apart: `Kind::Rock` in `Kind::Rock(m)`.
    Pattern(Node<'t>),
}

#[derive(Clone)]
enum Def<'t> {
    /// Path written after `use`, as seen from the place of the `use`.
    Import(Vec<String>),
    /// Declared in this file, by its qualified name.
    Item(String),
    /// `type Alias = ...;`
    Alias(Node<'t>),
    /// `T` in `type Alias<T> = ...;`
    AliasParam,
    /// `T: Draw`, with its bounds.
    TypeParam(Vec<Node<'t>>),
    /// `self` and `Self`, by the node of the type.
    Itself(Node<'t>),
    /// Variable, and the steps from its source (`Some(x)` gives `[]`).
    Variable(Source<'t>, Vec<&'static str>),
    Opaque,
}

pub struct RustScopes<'t, 's> {
    source: &'s str,
    decls: Decls<Def<'t>>,
    /// Names given by `mod name`.
    mods: HashSet<String>,
    /// Ranges of the inline `mod name { ... }` blocks.
    inline_mods: Vec<(usize, usize)>,
    /// `(declaration, its type, depth of the blocks and modules around it)`.
    typed: Vec<(String, Source<'t>, u32)>,
    fixed: Vec<(String, String, u32)>,
    supertraits: Vec<(String, Node<'t>, u32)>,
    /// Type of the `impl path::Type` blocks.
    implemented: Vec<Node<'t>>,
    /// Types and functions, with the depth of their declaration.
    items: Vec<(String, u32)>,
    /// `(name, path, position, is public, depth)`
    imports: Vec<(String, Vec<String>, usize, bool, u32)>,
    /// `(path, position, is public)` of `use path::*`.
    globs: Vec<(Vec<String>, usize, bool)>,
    /// See `ExtractedFile::types`.
    pub types: Vec<(String, String)>,
}

/// Where a node stands while the tree is walked.
#[derive(Clone, Copy)]
struct Place<'t> {
    /// `impl` or `trait` around the node.
    container: Option<Node<'t>>,
    /// Range in which the items declared here are visible.
    items: (usize, usize),
    /// End of the enclosing block.
    block_end: usize,
    /// Function bodies and inline modules around the node.
    depth: u32,
    in_function: bool,
}

/// Callee name and receiver, as stored in `ExtractedEdge`.
pub type Callee = (String, Option<String>);

impl<'t, 's> RustScopes<'t, 's> {
    pub fn collect(root: Node<'t>, source: &'s str) -> Self {
        let mut scopes = Self {
            source,
            decls: Decls::new(),
            mods: HashSet::new(),
            inline_mods: Vec::new(),
            typed: Vec::new(),
            fixed: Vec::new(),
            supertraits: Vec::new(),
            implemented: Vec::new(),
            items: Vec::new(),
            imports: Vec::new(),
            globs: Vec::new(),
            types: Vec::new(),
        };
        let mut levels = vec![Place {
            container: None,
            items: (0, source.len() + 1),
            block_end: source.len() + 1,
            depth: 0,
            in_function: false,
        }];
        let mut tree = root.walk();
        while let Some(&place) = levels.last() {
            let node = tree.node();
            let inner = if node.child_count() == 0 {
                place
            } else {
                scopes.enter(node, place)
            };
            if tree.goto_first_child() {
                levels.push(inner);
                continue;
            }
            while !tree.goto_next_sibling() {
                levels.pop();
                if !tree.goto_parent() {
                    break;
                }
            }
        }
        scopes.decls.sort();
        scopes.inline_mods.sort_unstable();
        scopes.describe_types();
        scopes
    }

    /// Records what a node declares, and returns the place of its children.
    fn enter(&mut self, node: Node<'t>, place: Place<'t>) -> Place<'t> {
        let mut inner = place;
        let (start, end) = (node.start_byte(), node.end_byte());
        match node.kind() {
            "block" => {
                inner.block_end = end;
                if place.in_function {
                    inner.items = (start, end);
                }
            }
            "mod_item" => {
                if let Some(name) = self.field(node, "name") {
                    let def = Def::Item(name.to_string());
                    self.decls.add(name, place.items.0, place.items.1, def);
                    self.mods.insert(name.to_string());
                    if node.child_by_field_name("body").is_some() {
                        // Its symbols are those of the file.
                        self.fixed
                            .push((name.to_string(), "@".to_string(), place.depth));
                        self.inline_mods.push((start, end));
                        inner.items = (start, end);
                        inner.block_end = end;
                        inner.depth += 1;
                        inner.container = None;
                    }
                }
            }
            "use_declaration" => {
                if let Some(argument) = node.child_by_field_name("argument") {
                    self.add_imports(argument, node, place);
                }
            }
            "struct_item" | "union_item" => {
                if let Some(name) = self.field(node, "name") {
                    self.add_item(name, place);
                    self.add_type_params(node);
                    if let Some(body) = node.child_by_field_name("body") {
                        self.add_fields(name, body, place.depth);
                    }
                }
            }
            "enum_item" => {
                if let Some(name) = self.field(node, "name") {
                    self.add_item(name, place);
                    self.add_type_params(node);
                    self.fixed
                        .push((format!("{name}::*"), format!("@{name}"), place.depth));
                    let mut cursor = node.walk();
                    let body = node.child_by_field_name("body");
                    let variants: Vec<Node<'t>> =
                        body.map_or(Vec::new(), |b| b.named_children(&mut cursor).collect());
                    for variant in variants {
                        if let Some(variant_name) = self.field(variant, "name")
                            && let Some(body) = variant.child_by_field_name("body")
                        {
                            self.add_fields(&join(name, variant_name), body, place.depth);
                        }
                    }
                }
            }
            "trait_item" => {
                if let Some(name) = node.child_by_field_name("name")
                    && let Some(text) = self.text(name)
                {
                    self.add_item(text, place);
                    self.add_type_params(node);
                    self.add_self(node, name);
                    if let Some(bounds) = node.child_by_field_name("bounds") {
                        // The trait gives access to the methods of the one that it extends.
                        self.supertraits
                            .push((format!("{text}::^"), bounds, place.depth));
                    }
                    inner.container = Some(node);
                    inner.in_function = false;
                }
            }
            "impl_item" => {
                if let Some(ty) = node.child_by_field_name("type") {
                    self.add_type_params(node);
                    self.add_self(node, ty);
                    self.add_associated_types(node);
                    if self.text(ty).is_some_and(|text| text.contains("::")) {
                        self.implemented.push(ty);
                    }
                    inner.container = Some(node);
                    inner.in_function = false;
                }
            }
            "function_item" | "function_signature_item" => {
                if let Some(name) = self.field(node, "name") {
                    let container = self.container_name(place);
                    if container.is_empty() {
                        self.add_item(name, place);
                    }
                    self.add_type_params(node);
                    self.add_parameters(node, node);
                    if let Some(returned) = node.child_by_field_name("return_type") {
                        let name = format!("{}()", join(&container, name));
                        self.typed.push((name, Source::Type(returned), place.depth));
                    }
                }
                inner.in_function = true;
                inner.container = None;
                inner.depth += 1;
            }
            "const_item" | "static_item" => {
                if let (Some(name), Some(ty)) =
                    (self.field(node, "name"), node.child_by_field_name("type"))
                {
                    let container = self.container_name(place);
                    if container.is_empty() {
                        let (from, to) = place.items;
                        let def = Def::Variable(Source::Type(ty), Vec::new());
                        self.decls.add(name, from, to, def);
                    }
                    let name = join(&container, name);
                    self.typed.push((name, Source::Type(ty), place.depth));
                }
            }
            "type_item" => {
                if let (Some(name), Some(ty)) =
                    (self.field(node, "name"), node.child_by_field_name("type"))
                {
                    let container = self.container_name(place);
                    if container.is_empty() {
                        self.decls
                            .add(name, place.items.0, place.items.1, Def::Alias(ty));
                    }
                    if let Some(param) = self.first_type_param(node) {
                        let (from, to) = (node.start_byte(), node.end_byte());
                        self.decls.add(param, from, to, Def::AliasParam);
                    }
                    let name = join(&container, name);
                    self.typed.push((name, Source::Type(ty), place.depth));
                }
            }
            "let_declaration" => {
                let source = match node.child_by_field_name("type") {
                    Some(ty) if self.text(ty) != Some("_") => Some(Source::Type(ty)),
                    _ => node.child_by_field_name("value").map(Source::Value),
                };
                if let Some(pattern) = node.child_by_field_name("pattern") {
                    self.bind(pattern, source, Vec::new(), (end, place.block_end));
                }
            }
            "let_condition" => {
                if let (Some(pattern), Some(value)) = (
                    node.child_by_field_name("pattern"),
                    node.child_by_field_name("value"),
                ) {
                    let to = condition_end(node);
                    self.bind(pattern, Some(Source::Value(value)), Vec::new(), (end, to));
                }
            }
            "match_arm" => {
                let value = node
                    .parent()
                    .and_then(|block| block.parent())
                    .and_then(|m| m.child_by_field_name("value"));
                let mut cursor = node.walk();
                let pattern = node
                    .child_by_field_name("pattern")
                    .and_then(|p| p.named_children(&mut cursor).next());
                if let Some(pattern) = pattern {
                    let source = value.map(Source::Value);
                    self.bind(pattern, source, Vec::new(), (pattern.end_byte(), end));
                }
            }
            "for_expression" => {
                if let (Some(pattern), Some(value), Some(body)) = (
                    node.child_by_field_name("pattern"),
                    node.child_by_field_name("value"),
                    node.child_by_field_name("body"),
                ) {
                    let range = (body.start_byte(), end);
                    self.bind(pattern, Some(Source::Value(value)), vec!["[]"], range);
                }
            }
            "closure_expression" => self.add_closure_parameters(node),
            _ => {}
        }
        inner
    }

    fn text(&self, node: Node) -> Option<&'s str> {
        self.source.get(node.byte_range()).map(str::trim)
    }

    fn field(&self, node: Node, name: &str) -> Option<&'s str> {
        self.text(node.child_by_field_name(name)?)
            .filter(|text| !text.is_empty())
    }

    fn add_item(&mut self, name: &str, place: Place) {
        let (from, to) = place.items;
        self.decls.add(name, from, to, Def::Item(name.to_string()));
        if !place.in_function {
            self.items.push((name.to_string(), place.depth));
        }
    }

    fn add_self(&mut self, node: Node<'t>, ty: Node<'t>) {
        for name in ["self", "Self"] {
            self.decls
                .add(name, node.start_byte(), node.end_byte(), Def::Itself(ty));
        }
    }

    /// `Self::Output` is the one of this `impl` block: the type may have others, one for each
    /// trait that it implements.
    fn add_associated_types(&mut self, block: Node<'t>) {
        let Some(body) = block.child_by_field_name("body") else {
            return;
        };
        let mut cursor = body.walk();
        for item in body.named_children(&mut cursor) {
            if item.kind() == "type_item"
                && let (Some(name), Some(ty)) =
                    (self.field(item, "name"), item.child_by_field_name("type"))
            {
                let (from, to) = (block.start_byte(), block.end_byte());
                let name = format!("Self::{name}");
                self.decls.add(&name, from, to, Def::Alias(ty));
            }
        }
    }

    /// `Motion` in `impl Motion { ... }` and `trait Motion { ... }`, empty elsewhere.
    fn container_name(&self, place: Place<'t>) -> String {
        let Some(container) = place.container else {
            return String::new();
        };
        let field = if container.kind() == "trait_item" {
            "name"
        } else {
            "type"
        };
        self.field(container, field)
            .map(base_type_name)
            .unwrap_or_default()
    }

    fn add_fields(&mut self, owner: &str, body: Node<'t>, depth: u32) {
        let mut cursor = body.walk();
        if body.kind() == "ordered_field_declaration_list" {
            let types = body.children_by_field_name("type", &mut cursor);
            for (i, ty) in types.enumerate() {
                self.typed
                    .push((format!("{owner}::{i}"), Source::Type(ty), depth));
            }
            return;
        }
        for field in body.named_children(&mut cursor) {
            if let (Some(name), Some(ty)) =
                (self.field(field, "name"), field.child_by_field_name("type"))
            {
                self.typed
                    .push((join(owner, name), Source::Type(ty), depth));
            }
        }
    }

    fn first_type_param(&self, node: Node<'t>) -> Option<&'s str> {
        let params = node.child_by_field_name("type_parameters")?;
        let mut cursor = params.walk();
        let first = params
            .named_children(&mut cursor)
            .find(|p| p.kind() == "type_parameter")?;
        self.field(first, "name")
    }

    fn add_type_params(&mut self, node: Node<'t>) {
        let mut params: HashMap<&'s str, Vec<Node<'t>>> = HashMap::new();
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            let mut inner = child.walk();
            match child.kind() {
                "type_parameters" => {
                    for param in child.named_children(&mut inner) {
                        if param.kind() == "type_parameter"
                            && let Some(name) = self.field(param, "name")
                        {
                            let bounds = param.child_by_field_name("bounds");
                            params.entry(name).or_default().extend(bounds);
                        }
                    }
                }
                "where_clause" => {
                    for predicate in child.named_children(&mut inner) {
                        if let Some(name) = self.field(predicate, "left")
                            && let Some(bounds) = params.get_mut(name)
                        {
                            bounds.extend(predicate.child_by_field_name("bounds"));
                        }
                    }
                }
                _ => {}
            }
        }
        for (name, bounds) in params {
            let def = Def::TypeParam(bounds);
            self.decls
                .add(name, node.start_byte(), node.end_byte(), def);
        }
    }

    fn add_parameters(&mut self, function: Node<'t>, scope: Node<'t>) {
        let Some(params) = function.child_by_field_name("parameters") else {
            return;
        };
        let mut cursor = params.walk();
        for param in params.named_children(&mut cursor) {
            if let (Some(pattern), Some(ty)) = (
                param.child_by_field_name("pattern"),
                param.child_by_field_name("type"),
            ) {
                let range = (scope.start_byte(), scope.end_byte());
                self.bind(pattern, Some(Source::Type(ty)), Vec::new(), range);
            }
        }
    }

    fn add_closure_parameters(&mut self, closure: Node<'t>) {
        self.add_parameters(closure, closure);
        let Some(params) = closure.child_by_field_name("parameters") else {
            return;
        };
        let mut cursor = params.walk();
        let params: Vec<Node<'t>> = params.named_children(&mut cursor).collect();
        let call = closure
            .parent()
            .filter(|arguments| arguments.kind() == "arguments")
            .and_then(|arguments| arguments.parent())
            .and_then(|call| call.child_by_field_name("function"))
            .filter(|function| function.kind() == "field_expression");
        let method = call.and_then(|f| self.field(f, "field")).unwrap_or("");
        let on = call.and_then(|f| f.child_by_field_name("value"));
        let range = (closure.start_byte(), closure.end_byte());
        for (i, param) in params.iter().enumerate() {
            if param.kind() == "parameter" {
                continue;
            }
            // `map.retain(|key, value| ...)` has two parameters for one element.
            let is_element = match method {
                "retain" | "retain_mut" => params.len() == 1,
                "fold" => i == 1,
                _ => rust_std::passes_elements(method),
            };
            let source = on.filter(|_| is_element).map(Source::Value);
            self.bind(*param, source, vec!["[]"], range);
        }
    }

    /// Declares the variables of a pattern.
    fn bind(
        &mut self,
        pattern: Node<'t>,
        source: Option<Source<'t>>,
        steps: Vec<&'static str>,
        range: (usize, usize),
    ) {
        const INDEXES: [&str; 4] = ["0", "1", "2", "3"];
        let mut stack = vec![(pattern, source, steps)];
        while let Some((node, source, steps)) = stack.pop() {
            let mut cursor = node.walk();
            let children: Vec<Node<'t>> = node
                .named_children(&mut cursor)
                .filter(|c| !matches!(c.kind(), "mutable_specifier" | "line_comment"))
                .collect();
            let extended = |step: &'static str| {
                let mut steps = steps.clone();
                steps.push(step);
                steps
            };
            match node.kind() {
                "identifier" | "shorthand_field_identifier" => {
                    // `None`, `MAX`: a constant, not a variable.
                    if let Some(name) = self.text(node)
                        && !name.starts_with(|c: char| c.is_uppercase())
                    {
                        let def = source.map_or(Def::Opaque, |s| Def::Variable(s, steps));
                        self.decls.add(name, range.0, range.1, def);
                    }
                }
                "tuple_pattern" => {
                    for (i, child) in positions(node, None) {
                        let source = source.filter(|_| i < INDEXES.len());
                        stack.push((child, source, extended(INDEXES[i.min(3)])));
                    }
                }
                "tuple_struct_pattern" => {
                    let ty = node.child_by_field_name("type");
                    let name = ty.and_then(|ty| self.text(ty)).unwrap_or("");
                    for (i, child) in positions(node, ty) {
                        let (source, steps) = match name {
                            "Some" | "Ok" => (source, extended("[]")),
                            "Err" => (None, Vec::new()),
                            _ => {
                                let source = ty.filter(|_| i < INDEXES.len()).map(Source::Pattern);
                                (source, vec![INDEXES[i.min(3)]])
                            }
                        };
                        stack.push((child, source, steps));
                    }
                }
                "struct_pattern" => {
                    let ty = node.child_by_field_name("type");
                    for child in children.into_iter().filter(|c| c.kind() == "field_pattern") {
                        // The field is found by its name, when the variable is evaluated.
                        let inner = child.child_by_field_name("pattern");
                        let name = child.child_by_field_name("name");
                        if let Some(bound) = inner.or(name) {
                            stack.push((bound, ty.and(name).map(Source::Pattern), Vec::new()));
                        }
                    }
                }
                "slice_pattern" => {
                    for child in children {
                        stack.push((child, source, extended("[]")));
                    }
                }
                "mut_pattern" | "ref_pattern" | "reference_pattern" | "captured_pattern"
                | "or_pattern" | "match_pattern" => {
                    for child in children {
                        stack.push((child, source, steps.clone()));
                    }
                }
                _ => {}
            }
        }
    }

    fn add_imports(&mut self, argument: Node<'t>, item: Node<'t>, place: Place) {
        let mut cursor = item.walk();
        let is_public = item
            .children(&mut cursor)
            .any(|c| c.kind() == "visibility_modifier");
        let is_visible = !place.in_function;
        let mut stack = vec![(argument, Vec::<String>::new())];
        let mut count = 0;
        while let Some((node, prefix)) = stack.pop() {
            count += 1;
            if count > MAX_IMPORTS {
                break;
            }
            let path_of = |node: Option<Node>| -> Option<Vec<String>> {
                let mut path = prefix.clone();
                if let Some(node) = node {
                    let text = self.text(node)?;
                    path.extend(text.split("::").map(|s| s.trim().to_string()));
                    path.retain(|s| !s.is_empty());
                }
                Some(path)
            };
            let (name, path) = match node.kind() {
                "use_list" => {
                    let mut cursor = node.walk();
                    stack.extend(
                        node.named_children(&mut cursor)
                            .map(|c| (c, prefix.clone())),
                    );
                    continue;
                }
                "scoped_use_list" => {
                    if let Some(path) = path_of(node.child_by_field_name("path"))
                        && let Some(list) = node.child_by_field_name("list")
                    {
                        stack.push((list, path));
                    }
                    continue;
                }
                "use_wildcard" => {
                    let mut cursor = node.walk();
                    if let Some(path) = path_of(node.named_children(&mut cursor).next())
                        && is_visible
                    {
                        self.globs.push((path, item.start_byte(), is_public));
                    }
                    continue;
                }
                "use_as_clause" => (
                    self.field(node, "alias").map(str::to_string),
                    path_of(node.child_by_field_name("path")),
                ),
                "identifier" | "scoped_identifier" | "self" | "crate" => {
                    (None, path_of(Some(node)))
                }
                _ => continue,
            };
            let Some(mut path) = path else { continue };
            // `use fs::{self}`
            if path.len() > 1 && path.last().is_some_and(|s| s == "self") {
                path.pop();
            }
            let Some(name) = name.or_else(|| path.last().cloned()) else {
                continue;
            };
            if name == "_" {
                continue;
            }
            if is_visible {
                let import = (
                    name.clone(),
                    path.clone(),
                    item.start_byte(),
                    is_public,
                    place.depth,
                );
                self.imports.push(import);
            }
            let (from, to) = place.items;
            self.decls.add(&name, from, to, Def::Import(path));
        }
    }

    /// Fills `types`. A name declared several times keeps the declaration that is the least
    /// nested, or nothing when that is not enough.
    fn describe_types(&mut self) {
        let mut found: HashMap<String, (u32, Option<String>)> = HashMap::new();
        let mut add_ranked = |name: String, ty: Option<String>, rank: u32| {
            let entry = found.entry(name).or_insert_with(|| (rank, ty.clone()));
            if rank < entry.0 {
                *entry = (rank, ty);
            } else if rank == entry.0 && entry.1 != ty {
                // `impl Mul<f32>` and `impl Mul<Mat>` do not give the same type.
                let is_known = entry.1.is_some() && ty.is_some();
                entry.1 = is_known.then(|| "?".to_string());
            }
        };
        // The file itself declares the name: an import of an inline module does not count.
        for (name, depth) in &self.items {
            add_ranked(name.clone(), None, 2 * depth);
        }
        let fixed = std::mem::take(&mut self.fixed);
        // Imports that other modules do not see are marked with `-`.
        let import = |path: &[String], pos: usize, is_public: bool| {
            let module = match path {
                // `pub use glam::*;`
                [name] => self.other_module(name, pos),
                _ => None,
            };
            let ty = module.unwrap_or_else(|| self.path(path, pos, &Cell::new(EVAL_BUDGET)));
            let ty = ty.describe()?;
            Some(if is_public { ty } else { format!("-{ty}") })
        };
        for (name, path, pos, is_public, depth) in &self.imports {
            // `pub use` in a `mod prelude` comes before `use` in a `mod tests`.
            let rank = 2 * depth + u32::from(*depth > 0 && !is_public);
            add_ranked(name.clone(), import(path, *pos, *is_public), rank);
        }
        // `impl crate::Motion` says where `Motion` is, when nothing else does.
        for node in &self.implemented {
            let ty = self.ty(*node, &Cell::new(EVAL_BUDGET));
            if ty.wraps.is_empty()
                && let (Some(text), Some(path)) = (self.text(*node), ty.describe())
            {
                add_ranked(base_type_name(text), Some(format!("-{path}")), u32::MAX);
            }
        }
        let mut add = |name, ty, depth: u32| add_ranked(name, ty, 2 * depth);
        for (name, ty, depth) in fixed {
            add(name, Some(ty), depth);
        }
        for (name, bounds, depth) in &self.supertraits {
            let ty = self.bounds(std::slice::from_ref(bounds), &Cell::new(EVAL_BUDGET));
            add(name.clone(), ty.describe(), *depth);
        }
        for (name, source, depth) in &self.typed {
            let budget = Cell::new(EVAL_BUDGET);
            let Source::Type(node) = source else { continue };
            // The parts of a tuple are described under the name of the whole.
            let (wraps, tuple) = self.tuple(*node, &budget);
            if let Some(tuple) = tuple {
                let mut cursor = tuple.walk();
                for (i, part) in tuple.named_children(&mut cursor).enumerate() {
                    add(
                        format!("{name}::{i}"),
                        self.ty(part, &budget).describe(),
                        *depth,
                    );
                }
                add(name.clone(), Some(format!("{wraps}(")), *depth);
                continue;
            }
            add(name.clone(), self.ty(*node, &budget).describe(), *depth);
        }
        let globs: Vec<String> = self
            .globs
            .iter()
            .filter_map(|(path, pos, is_public)| import(path, *pos, *is_public))
            .collect();
        if !globs.is_empty() {
            add("*".to_string(), Some(globs.join("|")), 0);
        }
        self.types = found
            .into_iter()
            .filter_map(|(name, (_, ty))| Some((name, ty?)))
            .filter(|(name, ty)| ty.trim_start_matches('-').get(1..) != Some(name))
            .collect();
        self.types.sort();
    }

    /// Containers and tuple of a type such as `Option<(Motion, u8)>`.
    fn tuple(&self, node: Node<'t>, budget: &Cell<u32>) -> (String, Option<Node<'t>>) {
        let mut wraps = String::new();
        let mut node = node;
        for _ in 0..8 {
            match node.kind() {
                "tuple_type" => return (wraps, Some(node)),
                "reference_type" | "generic_type" | "array_type" => {
                    let whole = self.ty(node, budget);
                    if whole.known != Known::Nothing || whole.is_unknown() {
                        break;
                    }
                    let mut cursor = node.walk();
                    let inner = match node.kind() {
                        "reference_type" => node.child_by_field_name("type"),
                        "array_type" => {
                            wraps.push('*');
                            node.child_by_field_name("element")
                        }
                        _ => {
                            let name = self
                                .field(node, "type")
                                .map(base_type_name)
                                .unwrap_or_default();
                            let index = match rust_std::container(&name) {
                                Some(Container::Wrapper(wrap, index)) => {
                                    wraps.push_str(wrap);
                                    index
                                }
                                Some(Container::Transparent) => 0,
                                None => break,
                            };
                            node.child_by_field_name("type_arguments").and_then(|args| {
                                args.named_children(&mut cursor)
                                    .filter(|a| a.kind() != "lifetime")
                                    .nth(index)
                            })
                        }
                    };
                    let Some(inner) = inner else { break };
                    node = inner;
                }
                _ => break,
            }
        }
        (wraps, None)
    }

    /// Inline modules around a position.
    fn inline_depth(&self, pos: usize) -> usize {
        self.inline_mods
            .iter()
            .filter(|(from, to)| *from < pos && pos < *to)
            .count()
    }

    /// What a name means in a path: `chrono::mark` has nothing to do with a variable `chrono`.
    fn item(&self, name: &str, pos: usize) -> Option<&Def<'t>> {
        let is_item = |def: &Def| !matches!(def, Def::Variable(..) | Def::Opaque);
        let is_constant = name.starts_with(char::is_uppercase);
        self.decls
            .find(name, pos, |def| is_constant || is_item(def))
    }

    /// What a path such as `crate::motion::Motion` leads to.
    fn path(&self, segments: &[String], pos: usize, budget: &Cell<u32>) -> Ty {
        if !spend(budget) {
            return Ty::UNKNOWN;
        }
        let Some(first) = segments.first() else {
            return Ty::UNKNOWN;
        };
        let rest = |ty: Ty, segments: &[String]| segments.iter().fold(ty, |ty, s| ty.then(s));
        if let ([of, name], others) = segments.split_at(segments.len().min(2))
            && of == "Self"
            && let name = format!("Self::{name}")
            && let Some(Def::Alias(ty)) = self.decls.get(&name, pos)
            && let ty = self.ty(*ty, budget)
            // A tuple is described under the name of the type: `Motion::Item`.
            && ty.known != Known::Nothing
        {
            return rest(ty, others);
        }
        match first.as_str() {
            "crate" => rest(Ty::path("crate"), &segments[1..]),
            "self" if segments.len() > 1 => {
                let supers = segments[1..].iter().take_while(|s| *s == "super").count();
                if supers > 0 {
                    return self.path(&segments[1..], pos, budget);
                }
                rest(Ty::path(""), &segments[1..])
            }
            "super" => {
                let supers = segments.iter().take_while(|s| *s == "super").count();
                let outer = supers.saturating_sub(self.inline_depth(pos));
                let base = (0..outer).fold(Ty::path(""), |ty, _| ty.then("super"));
                rest(base, &segments[supers..])
            }
            "std" | "core" | "alloc" => rest(Ty::package("std"), &segments[1..]),
            name if rust_std::is_primitive(name) && self.item(name, pos).is_none() => {
                rest(Ty::package("std::primitive"), &segments[1..])
            }
            name => {
                let base = match self.item(name, pos) {
                    // `use scan::scan;`: the first one is a module or a package.
                    Some(Def::Import(path)) if path[0] == name && path.len() > 1 => {
                        let is_same = path[..] == *segments;
                        let base = if self.mods.contains(name) {
                            Ty::path(name)
                        } else {
                            Ty::package(name)
                        };
                        if is_same {
                            base
                        } else {
                            rest(base, &path[1..])
                        }
                    }
                    Some(Def::Import(path)) if path[..] == [name] => {
                        if self.mods.contains(name) {
                            Ty::path(name)
                        } else {
                            Ty::package(name)
                        }
                    }
                    Some(def) => self.def(name, def, pos, budget),
                    None if segments.len() == 1 || name.starts_with(char::is_uppercase) => {
                        self.prelude(name)
                    }
                    None => Ty::package(name),
                };
                rest(base, &segments[1..])
            }
        }
    }

    /// A name that the file does not declare.
    fn prelude(&self, name: &str) -> Ty {
        match name {
            "String" => Ty::package("std::string::String"),
            "Default"
            | "Iterator"
            | "Clone"
            | "Copy"
            | "Send"
            | "Sync"
            | "Drop"
            | "Fn"
            | "FnMut"
            | "FnOnce"
            | "Into"
            | "From"
            | "AsRef"
            | "AsMut"
            | "ToString"
            | "PartialEq"
            | "Eq"
            | "PartialOrd"
            | "Ord"
            | "IntoIterator"
            | "DoubleEndedIterator"
            | "ExactSizeIterator"
            | "Extend"
            | "ToOwned"
            | "TryFrom"
            | "TryInto" => Ty::package(format!("std::prelude::{name}")),
            _ if rust_std::container(name).is_some() => Ty::package(format!("std::{name}")),
            // From `use something::*`, or from a macro.
            _ => Ty::path(name),
        }
    }

    fn def(&self, name: &str, def: &Def<'t>, pos: usize, budget: &Cell<u32>) -> Ty {
        match def {
            Def::Import(path) => self.path(path, pos, budget),
            Def::Item(path) => Ty::path(path.clone()),
            Def::AliasParam => Ty::path("$"),
            Def::Alias(ty)
                if ty
                    .parent()
                    .is_some_and(|item| self.first_type_param(item).is_some()) =>
            {
                Ty::path(name)
            }
            Def::Alias(ty) => match self.ty(*ty, budget) {
                ty if ty.is_unknown() => Ty::path(name),
                ty => ty,
            },
            Def::TypeParam(bounds) => self.bounds(bounds, budget),
            Def::Itself(ty) if ty.parent().is_some_and(|p| p.kind() == "trait_item") => {
                self.text(*ty).map_or(Ty::UNKNOWN, Ty::path)
            }
            Def::Itself(ty) => self.ty(*ty, budget),
            Def::Variable(source, steps) => {
                let base = match source {
                    Source::Type(ty) => self.ty(*ty, budget),
                    Source::Value(value) => self.value(*value, budget),
                    Source::Pattern(node) => self.pattern(*node, budget),
                };
                steps.iter().fold(base, |ty, s| step(&ty, s))
            }
            Def::Opaque => Ty::UNKNOWN,
        }
    }

    /// `Kind::Rock` for `Kind::Rock(m)`, `Kind::Wat::m` for the field `m` of `Kind::Wat { m }`.
    fn pattern(&self, node: Node<'t>, budget: &Cell<u32>) -> Ty {
        if matches!(
            node.kind(),
            "field_identifier" | "shorthand_field_identifier"
        ) {
            let ty = node
                .parent()
                .and_then(|field| field.parent())
                .and_then(|pattern| pattern.child_by_field_name("type"));
            return match (ty, self.text(node)) {
                (Some(ty), Some(name)) => self.pattern(ty, budget).then(name),
                _ => Ty::UNKNOWN,
            };
        }
        self.named(node, budget)
    }

    /// Type, variant or module named by an identifier or a path.
    fn named(&self, node: Node<'t>, budget: &Cell<u32>) -> Ty {
        let Some(text) = self.text(node) else {
            return Ty::UNKNOWN;
        };
        if text.contains(['<', '(', '[']) {
            return match (node.child_by_field_name("path"), self.field(node, "name")) {
                // `<Motion as Draw>::at`, `Vec::<Motion>::new`
                (Some(path), Some(name)) => self.named_type(path, budget).then(name),
                _ => Ty::UNKNOWN,
            };
        }
        let segments: Vec<String> = text.split("::").map(|s| s.trim().to_string()).collect();
        if segments.iter().any(String::is_empty) || segments.len() > 16 {
            // `::somelib::f`
            return match &segments[..] {
                [first, rest @ ..] if first.is_empty() && !rest.is_empty() => {
                    rest.iter().fold(Ty::package(""), |ty, s| ty.then(s))
                }
                _ => Ty::UNKNOWN,
            };
        }
        self.path(&segments, node.start_byte(), budget)
    }

    fn named_type(&self, node: Node<'t>, budget: &Cell<u32>) -> Ty {
        let mut cursor = node.walk();
        match node.kind() {
            "bracketed_type" => match node.named_children(&mut cursor).next() {
                Some(inner) if inner.kind() == "qualified_type" => {
                    match inner.child_by_field_name("type") {
                        Some(ty) => self.ty(ty, budget),
                        None => Ty::UNKNOWN,
                    }
                }
                Some(inner) => self.ty(inner, budget),
                None => Ty::UNKNOWN,
            },
            "generic_type" => self.ty(node, budget),
            _ => self.named(node, budget),
        }
    }

    /// Trait to which the methods of a `T: Draw` belong.
    fn bounds(&self, bounds: &[Node<'t>], budget: &Cell<u32>) -> Ty {
        let mut external = Ty::UNKNOWN;
        let mut own = Ty::UNKNOWN;
        for bound in bounds {
            let mut cursor = bound.walk();
            for node in bound.named_children(&mut cursor) {
                if matches!(node.kind(), "lifetime" | "removed_trait_bound") {
                    continue;
                }
                match self.ty(node, budget) {
                    ty if matches!(ty.known, Known::Package(_)) || !ty.wraps.is_empty() => {
                        external = ty;
                    }
                    // Several traits of the repository: the method may come from any of them.
                    ty if ty.is_unknown() || !own.is_unknown() => return Ty::UNKNOWN,
                    ty => own = ty,
                }
            }
        }
        if own.is_unknown() { external } else { own }
    }

    fn ty(&self, node: Node<'t>, budget: &Cell<u32>) -> Ty {
        if !spend(budget) {
            return Ty::UNKNOWN;
        }
        match node.kind() {
            "primitive_type" | "unit_type" | "function_type" => Ty::package("std::primitive"),
            "type_identifier" if self.text(node) == Some("_") => Ty::UNKNOWN,
            "type_identifier"
            | "scoped_type_identifier"
            | "identifier"
            | "scoped_identifier"
            | "self" => match self.named(node, budget) {
                // `std::fmt::Result`
                ty if ty.wraps.is_empty()
                    && matches!(&ty.known, Known::Package(p) if p.ends_with("::Result")) =>
                {
                    Ty::UNKNOWN.inside("~")
                }
                ty => ty,
            },
            "reference_type" | "pointer_type" => self.child_type(node, "type", budget),
            "array_type" => match node.child_by_field_name("element") {
                Some(element) => self.ty(element, budget).inside("*"),
                None => Ty::UNKNOWN,
            },
            "generic_type" => self.generic_type(node, budget),
            "dynamic_type" => self.child_type(node, "trait", budget),
            "abstract_type" => match node.child_by_field_name("trait") {
                Some(of) if of.kind() == "generic_type" => self
                    .iterator_item(of, budget)
                    .unwrap_or_else(|| self.ty(of, budget)),
                Some(of) => self.ty(of, budget),
                None => Ty::UNKNOWN,
            },
            // `Draw + Send`
            "bounded_type" => {
                let mut cursor = node.walk();
                match node
                    .named_children(&mut cursor)
                    .find(|c| c.kind() != "lifetime")
                {
                    Some(first) => self.ty(first, budget),
                    None => Ty::UNKNOWN,
                }
            }
            _ => Ty::UNKNOWN,
        }
    }

    fn child_type(&self, node: Node<'t>, field: &str, budget: &Cell<u32>) -> Ty {
        node.child_by_field_name(field)
            .map_or(Ty::UNKNOWN, |ty| self.ty(ty, budget))
    }

    /// `Motion` for `Iterator<Item = Motion>`.
    fn iterator_item(&self, node: Node<'t>, budget: &Cell<u32>) -> Option<Ty> {
        let args = node.child_by_field_name("type_arguments")?;
        let mut cursor = args.walk();
        let item = args
            .named_children(&mut cursor)
            .find(|arg| arg.kind() == "type_binding" && self.field(*arg, "name") == Some("Item"))?;
        Some(self.child_type(item, "type", budget).inside("*"))
    }

    fn generic_type(&self, node: Node<'t>, budget: &Cell<u32>) -> Ty {
        let Some(base) = node.child_by_field_name("type") else {
            return Ty::UNKNOWN;
        };
        if let Some(items) = self.iterator_item(node, budget) {
            return items;
        }
        let named = self.named(base, budget);
        let name = self.text(base).map(base_type_name).unwrap_or_default();
        let is_std = match &named.known {
            Known::Package(path) => path.starts_with("std") || name == "Result",
            // `type Result<T> = std::result::Result<T, Error>;`
            _ => name == "Result",
        };
        let mut cursor = node.walk();
        let args: Vec<Node<'t>> =
            node.child_by_field_name("type_arguments")
                .map_or(Vec::new(), |args| {
                    args.named_children(&mut cursor)
                        .filter(|a| a.kind() != "lifetime")
                        .collect()
                });
        // The original name, when it was imported under another one.
        let name = match &named.known {
            Known::Package(path) if is_std => path.rsplit("::").next().unwrap_or(&name),
            _ => &name,
        };
        if is_std && let Some(container) = rust_std::container(name) {
            let (wrap, index) = match container {
                Container::Wrapper(wrap, index) => (wrap, index),
                Container::Transparent => ("", 0),
            };
            return match args.get(index) {
                Some(arg) => self.ty(*arg, budget).inside(wrap),
                None => Ty::UNKNOWN.inside(wrap),
            };
        }
        // The meaning of the argument is only known once the type itself is found.
        let path = match &named.known {
            Known::Path(path) | Known::Package(path) => path,
            Known::Nothing => return named,
        };
        let is_item = matches!(self.item(path, node.start_byte()), Some(Def::Item(_)));
        if is_std || is_item || !named.wraps.is_empty() {
            return named;
        }
        let is_outside = |arg: &Ty| matches!(arg.known, Known::Package(_));
        let arg = match rust_std::container(name) {
            Some(Container::Wrapper(_, index)) => args.get(index).map(|a| self.ty(*a, budget)),
            _ => {
                let mut args: Vec<Ty> = args.iter().map(|a| self.ty(*a, budget)).collect();
                let first = args.iter().position(|a| !is_outside(a)).unwrap_or(0);
                (first < args.len()).then(|| args.swap_remove(first))
            }
        };
        let applied = arg.map(|arg| format!("{path}<{}>", arg.receiver()));
        match (applied, &named.known) {
            (None, _) => named,
            (Some(applied), Known::Path(_)) => Ty::path(applied),
            (Some(applied), _) => Ty::package(applied),
        }
    }

    fn value(&self, node: Node<'t>, budget: &Cell<u32>) -> Ty {
        if !spend(budget) {
            return Ty::UNKNOWN;
        }
        let first = || {
            let mut cursor = node.walk();
            let found = node
                .named_children(&mut cursor)
                .find(|c| c.kind() != "line_comment");
            found.map_or(Ty::UNKNOWN, |child| self.value(child, budget))
        };
        let last = |node: Node<'t>| {
            let mut cursor = node.walk();
            let found = node
                .named_children(&mut cursor)
                .filter(|c| !matches!(c.kind(), "line_comment" | "label"))
                .last();
            found.map_or(Ty::UNKNOWN, |child| self.value(child, budget))
        };
        match node.kind() {
            "identifier" | "self" => match self.text(node) {
                Some("None") => Ty::UNKNOWN.inside("~"),
                Some(name) => match self.decls.get(name, node.start_byte()) {
                    Some(def) => self.def(name, def, node.start_byte(), budget),
                    None => Ty::path(name),
                },
                None => Ty::UNKNOWN,
            },
            "scoped_identifier" => self.named(node, budget),
            "reference_expression" => match node.child_by_field_name("value") {
                Some(value) => self.value(value, budget),
                None => Ty::UNKNOWN,
            },
            "parenthesized_expression" | "await_expression" => first(),
            "try_expression" => step(&first(), "[]"),
            "unary_expression" => match first() {
                ty if self.text(node).is_some_and(|t| t.starts_with('*')) => ty,
                ty if matches!(ty.known, Known::Package(_)) => ty,
                ty if self.text(node).is_some_and(|t| t.starts_with('-')) => ty.then("neg()"),
                _ => Ty::UNKNOWN,
            },
            "range_expression" => Ty::package("std::primitive").inside("*"),
            "binary_expression" => {
                let side = |name: &str| node.child_by_field_name(name);
                let operator = side("operator").map_or("", |o| o.kind());
                if matches!(
                    operator,
                    "==" | "!=" | "<" | ">" | "<=" | ">=" | "&&" | "||"
                ) {
                    return Ty::package("std::primitive");
                }
                let value = |name| side(name).map_or(Ty::UNKNOWN, |n| self.value(n, budget));
                let is_outside =
                    |ty: &Ty| ty.wraps.is_empty() && matches!(ty.known, Known::Package(_));
                let left = value("left");
                if matches!(left.known, Known::Path(_)) {
                    return match operator {
                        "+" => left.then("add()"),
                        "-" => left.then("sub()"),
                        "*" => left.then("mul()"),
                        "/" => left.then("div()"),
                        _ => Ty::UNKNOWN,
                    };
                }
                // `2. * position`, where `position` may be of a type of the repository.
                match is_outside(&left).then(|| value("right")) {
                    Some(right) if !is_outside(&right) => Ty::UNKNOWN,
                    Some(right) if left == Ty::package("std::primitive") => right,
                    Some(_) => left,
                    None => Ty::UNKNOWN,
                }
            }
            "type_cast_expression" => self.child_type(node, "type", budget),
            "block" | "unsafe_block" | "else_clause" => last(node),
            "if_expression" => match node.child_by_field_name("consequence").map(last) {
                Some(ty) if !ty.is_unknown() => ty,
                _ => match node.child_by_field_name("alternative") {
                    Some(alternative) => self.value(alternative, budget),
                    None => Ty::UNKNOWN,
                },
            },
            "match_expression" => {
                let mut cursor = node.walk();
                let body = node.child_by_field_name("body");
                let arms: Vec<Node<'t>> = body.map_or(Vec::new(), |b| {
                    b.named_children(&mut cursor).take(4).collect()
                });
                arms.iter()
                    .filter_map(|arm| arm.child_by_field_name("value"))
                    .map(|value| self.value(value, budget))
                    .find(|ty| !ty.is_unknown())
                    .unwrap_or(Ty::UNKNOWN)
            }
            "struct_expression" => match node.child_by_field_name("name") {
                Some(name) => self.ty(name, budget),
                None => Ty::UNKNOWN,
            },
            "string_literal" | "raw_string_literal" | "char_literal" | "integer_literal"
            | "float_literal" | "boolean_literal" => Ty::package("std::primitive"),
            "array_expression" => first().inside("*"),
            "index_expression" => {
                let mut cursor = node.walk();
                let is_slice = node
                    .named_children(&mut cursor)
                    .nth(1)
                    .is_some_and(|index| index.kind() == "range_expression");
                match first() {
                    base if is_slice => base,
                    base => step(&base, "[i]"),
                }
            }
            "field_expression" => match node.child_by_field_name("value") {
                Some(value) => match self.field(node, "field") {
                    Some(name) => step(&self.value(value, budget), name),
                    None => Ty::UNKNOWN,
                },
                None => Ty::UNKNOWN,
            },
            "macro_invocation" => match self.field(node, "macro") {
                Some("vec") => Ty::UNKNOWN.inside("*"),
                Some("format") => Ty::package("std::string::String"),
                Some("include_str" | "concat" | "stringify" | "env" | "matches" | "line") => {
                    Ty::package("std::primitive")
                }
                _ => Ty::UNKNOWN,
            },
            "call_expression" => self.call(node, budget),
            _ => Ty::UNKNOWN,
        }
    }

    /// Type of what a call returns.
    fn call(&self, node: Node<'t>, budget: &Cell<u32>) -> Ty {
        let Some(mut function) = node.child_by_field_name("function") else {
            return Ty::UNKNOWN;
        };
        let mut turbofish = None;
        if function.kind() == "generic_function" {
            turbofish = function.child_by_field_name("type_arguments");
            match function.child_by_field_name("function") {
                Some(inner) => function = inner,
                None => return Ty::UNKNOWN,
            }
        }
        let argument = || {
            let args = node.child_by_field_name("arguments")?;
            let mut cursor = args.walk();
            args.named_children(&mut cursor)
                .find(|c| c.kind() != "line_comment")
        };
        let argument = || argument().map_or(Ty::UNKNOWN, |arg| self.value(arg, budget));
        if function.kind() == "field_expression" {
            let (Some(value), Some(name)) = (
                function.child_by_field_name("value"),
                self.field(function, "field"),
            ) else {
                return Ty::UNKNOWN;
            };
            if let Some(args) = turbofish {
                let mut cursor = args.walk();
                let Some(ty) = args.named_children(&mut cursor).next() else {
                    return Ty::UNKNOWN;
                };
                return match name {
                    "collect" | "sum" | "product" | "into" => self.ty(ty, budget),
                    "parse" => self.ty(ty, budget).inside("~"),
                    _ => Ty::UNKNOWN,
                };
            }
            return step(&self.value(value, budget), &format!("{name}()"));
        }
        if !matches!(function.kind(), "identifier" | "scoped_identifier") {
            return Ty::UNKNOWN;
        }
        let name = self.text(function).unwrap_or("");
        if matches!(name, "Some" | "Ok") {
            return argument().inside("~");
        }
        if function.kind() == "identifier"
            && let Some(Def::Variable(..) | Def::Opaque) =
                self.decls.get(name, function.start_byte())
        {
            // `callback()`
            return Ty::UNKNOWN;
        }
        // `Box::new(x)`, `Vec::with_capacity(n)`
        if let Some(path) = function.child_by_field_name("path") {
            let owner = self.named_type(path, budget);
            if !owner.wraps.is_empty() {
                return owner;
            }
            if let Known::Package(path) = &owner.known
                && path.starts_with("std")
                && let Some(container) = rust_std::container(path.rsplit("::").next().unwrap_or(""))
            {
                let is_new = matches!(
                    self.field(function, "name"),
                    Some("new" | "clone" | "from" | "pin")
                );
                return match container {
                    Container::Transparent if is_new => argument(),
                    Container::Transparent => Ty::UNKNOWN,
                    Container::Wrapper(wrap @ ("^" | "!"), _) if is_new => argument().inside(wrap),
                    Container::Wrapper(wrap, _) => Ty::UNKNOWN.inside(wrap),
                };
            }
            if matches!(&owner.known, Known::Package(p) if p == "std::prelude::Default") {
                return Ty::UNKNOWN;
            }
        }
        if turbofish.is_some() {
            return Ty::UNKNOWN;
        }
        let target = self.named(function, budget);
        if matches!(&target.known, Known::Package(p) if p == "std::mem::take" || p == "std::mem::replace")
        {
            return argument();
        }
        match &target.known {
            _ if !target.wraps.is_empty() => Ty::UNKNOWN,
            Known::Path(path) => Ty::path(format!("{path}()")),
            Known::Package(path) => Ty::package(format!("{path}()")),
            Known::Nothing => Ty::UNKNOWN,
        }
    }

    /// Receiver of `value.method()`.
    pub fn method_receiver(&self, value: Node<'t>) -> String {
        self.value(value, &Cell::new(EVAL_BUDGET)).receiver()
    }

    /// Receiver of `name()`: `None` for a function of this file.
    pub fn function_receiver(&self, name: &str, pos: usize) -> Callee {
        let mut name = name;
        let mut def = self.decls.get(name, pos);
        // `let at = Motion::at;`
        if let Some(Def::Variable(Source::Value(value), steps)) = def
            && steps.is_empty()
            && let Some(path) = self.text(*value)
        {
            let function = match value.kind() {
                "scoped_identifier" => path.rsplit_once("::").and_then(|(_, last)| {
                    Some((last.to_string(), Some(self.path_receiver(*value)?)))
                }),
                "identifier" if path != name => {
                    name = path;
                    def = self.decls.get(path, value.start_byte());
                    None
                }
                _ => None,
            };
            if let Some(function) = function {
                return function;
            }
        }
        let unknown = (name.to_string(), Some("?".to_string()));
        match def {
            Some(Def::Item(item)) => (item.clone(), None),
            Some(Def::Import(path)) => {
                let target = self.path(path, pos, &Cell::new(EVAL_BUDGET));
                let (prefix, path) = match &target.known {
                    Known::Path(path) if target.wraps.is_empty() => ("@", path),
                    Known::Package(path) if target.wraps.is_empty() => ("%", path),
                    _ => return unknown,
                };
                match path.rsplit_once("::") {
                    Some((owner, name)) => (name.to_string(), Some(format!("{prefix}{owner}"))),
                    None if prefix == "@" => (path.clone(), Some("@".to_string())),
                    None => unknown,
                }
            }
            // Whatever a variable holds, it is not the function that has the same name.
            Some(Def::Variable(..) | Def::Opaque) => {
                (name.to_string(), Some(rust_std::CLOSURE.to_string()))
            }
            Some(_) => unknown,
            // From `use something::*`, or from a macro.
            None => (name.to_string(), Some("@".to_string())),
        }
    }

    /// Receiver of `Motion::new()` or `module::function()`: what precedes the last segment.
    /// `None` when there is nothing to add to the name of the callee.
    pub fn path_receiver(&self, function: Node<'t>) -> Option<String> {
        let path = function.child_by_field_name("path")?;
        if let Some(name) = self.text(path)
            && let Some(module) = self.other_module(name, path.start_byte())
        {
            return self.usable_owner(module);
        }
        self.usable_owner(self.named_type(path, &Cell::new(EVAL_BUDGET)))
    }

    /// Module or package that the file names without declaring it: `glam` in `glam::vec3()`.
    fn other_module(&self, name: &str, pos: usize) -> Option<Ty> {
        let is_name = name.starts_with(|c: char| c.is_lowercase() || c == '_')
            && name.chars().all(|c| c.is_alphanumeric() || c == '_')
            && !matches!(name, "self" | "super" | "crate" | "std" | "core" | "alloc")
            && !rust_std::is_primitive(name);
        (is_name && self.item(name, pos).is_none()).then(|| Ty::package(name))
    }

    fn usable_owner(&self, owner: Ty) -> Option<String> {
        match &owner.known {
            Known::Package(path) if path.starts_with("std") => None,
            _ if !owner.wraps.is_empty() => None,
            _ => owner.describe(),
        }
    }

    /// Same as `path_receiver`, for a path written in the arguments of a macro.
    pub fn text_path_receiver(&self, path: &str, pos: usize) -> Option<String> {
        let segments: Vec<String> = path.split("::").map(|s| s.trim().to_string()).collect();
        let (_, owner) = segments.split_last()?;
        if let [name] = owner
            && let Some(module) = self.other_module(name, pos)
        {
            return self.usable_owner(module);
        }
        self.usable_owner(self.path(owner, pos, &Cell::new(EVAL_BUDGET)))
    }

    /// Receiver of `.method()` in the arguments of a macro, which are bare tokens: `tokens` are
    /// those that precede the dot.
    pub fn token_receiver(&self, tokens: &[Node<'t>]) -> String {
        let mut steps: Vec<String> = Vec::new();
        let mut end = tokens.len();
        let base = loop {
            let Some(last) = end.checked_sub(1) else {
                return "?".to_string();
            };
            let token = tokens[last];
            let text = self.text(token).unwrap_or("");
            let before = |n: usize| last.checked_sub(n).map(|i| tokens[i]);
            match token.kind() {
                "?" => {
                    steps.push("[]".to_string());
                    end = last;
                    continue;
                }
                "token_tree" if text.starts_with('[') => {
                    steps.push("[i]".to_string());
                    end = last;
                    continue;
                }
                "token_tree" if text.starts_with('(') => {
                    let Some(name) = before(1).filter(|n| n.kind() == "identifier") else {
                        return "?".to_string();
                    };
                    let call = format!("{}()", self.text(name).unwrap_or(""));
                    if before(2).is_some_and(|dot| dot.kind() == ".") {
                        steps.push(call);
                        end = last - 2;
                        continue;
                    }
                    let mut start = last - 1;
                    while start >= 2
                        && tokens[start - 1].kind() == "::"
                        && matches!(
                            tokens[start - 2].kind(),
                            "identifier" | "self" | "super" | "crate"
                        )
                    {
                        start -= 2;
                    }
                    let path = self
                        .source
                        .get(tokens[start].start_byte()..name.end_byte())
                        .unwrap_or("");
                    let segments: Vec<String> =
                        path.split("::").map(|s| s.trim().to_string()).collect();
                    let pos = tokens[start].start_byte();
                    let is_variable = segments.len() == 1
                        && matches!(
                            self.decls.get(path, pos),
                            Some(Def::Variable(..) | Def::Opaque)
                        );
                    if is_variable || matches!(path, "Some" | "Ok" | "Err") {
                        return "?".to_string();
                    }
                    let target = self.path(&segments, pos, &Cell::new(EVAL_BUDGET));
                    break match &target.known {
                        Known::Path(path) if target.wraps.is_empty() => {
                            Ty::path(format!("{path}()"))
                        }
                        Known::Package(path) if target.wraps.is_empty() => {
                            Ty::package(format!("{path}()"))
                        }
                        _ => Ty::UNKNOWN,
                    };
                }
                "identifier" | "self" | "integer_literal" => {
                    if before(1).is_some_and(|dot| dot.kind() == ".") {
                        steps.push(text.to_string());
                        end = last - 1;
                        continue;
                    }
                    if token.kind() == "integer_literal"
                        || before(1).is_some_and(|sep| sep.kind() == "::")
                    {
                        break Ty::UNKNOWN;
                    }
                    break self.value(token, &Cell::new(EVAL_BUDGET));
                }
                _ => return "?".to_string(),
            }
        };
        steps
            .iter()
            .rev()
            .fold(base, |ty, s| step(&ty, s))
            .receiver()
    }
}

/// Parts of a tuple pattern with their position. After `..`, positions are not known.
fn positions<'t>(node: Node<'t>, but: Option<Node<'t>>) -> Vec<(usize, Node<'t>)> {
    let mut found = Vec::new();
    let mut position = 0;
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        match child.kind() {
            "," => position += 1,
            "remaining_field_pattern" => position += MAX_IMPORTS,
            "line_comment" | "block_comment" => {}
            _ if child.is_named() && Some(child) != but => found.push((position, child)),
            _ => {}
        }
    }
    found
}

/// Follows a member, a call, or one of the steps of `rust_std::step`.
fn step(ty: &Ty, segment: &str) -> Ty {
    if ty.wraps.is_empty() {
        return ty.then(segment);
    }
    match rust_std::step(&ty.wraps, segment) {
        Some(wraps) => Ty {
            wraps,
            known: ty.known.clone(),
        },
        None => Ty::UNKNOWN,
    }
}

fn spend(budget: &Cell<u32>) -> bool {
    let left = budget.get();
    budget.set(left.saturating_sub(1));
    left > 0
}

/// End of the code that sees the variables of an `if let` or `while let`.
fn condition_end(node: Node) -> usize {
    let mut current = node;
    while let Some(parent) = current.parent() {
        match parent.kind() {
            "let_chain" | "binary_expression" | "parenthesized_expression" => current = parent,
            "if_expression" => {
                return parent
                    .child_by_field_name("consequence")
                    .map_or(parent.end_byte(), |c| c.end_byte());
            }
            _ => return parent.end_byte(),
        }
    }
    node.end_byte()
}
