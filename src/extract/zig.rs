use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use anyhow::{Context, Result};
use tree_sitter::{Node, Parser};

use crate::extract::{LanguageExtractor, parse_with_timeout, truncate_name};
use crate::model::{EdgeKind, ExtractedEdge, ExtractedFile, ExtractedSymbol, Language, SymbolKind};

pub struct ZigExtractor;

impl LanguageExtractor for ZigExtractor {
    fn language(&self) -> Language {
        Language::Zig
    }

    fn extract(&self, source: &str) -> Result<ExtractedFile> {
        let mut parser = Parser::new();
        parser
            .set_language(&tree_sitter_zig::LANGUAGE.into())
            .context("failed to load tree-sitter Zig grammar")?;

        let tree = parse_with_timeout(&mut parser, source, "Zig")?;
        let root = tree.root_node();

        let (import_file_aliases, stdlib_aliases) = collect_file_aliases(root, source);

        let mut collector = ZigCollector {
            source,
            file: ExtractedFile::default(),
            seen_edges: HashSet::new(),
            import_file_aliases,
            stdlib_aliases,
        };
        collector.walk_iterative(root);
        Ok(collector.file)
    }
}

const MAX_AST_DEPTH: usize = 512;
const MAX_INCLUDE_PATH_CHARS: usize = 256;

struct WalkFrame<'tree> {
    node: Node<'tree>,
    parent_symbol_index: Option<usize>,
    scope_prefix: Option<Rc<str>>,
    current_container: Option<Rc<str>>,
    in_container: bool,
    enclosing_callable_index: Option<usize>,
    depth: usize,
    leading_doc: String,
    /// When true, `node` is treated as a container whose direct children receive doc comments.
    collect_docs: bool,
    /// When true, the node's own return expression container belongs to the enclosing callable.
    is_else_branch: bool,
}

struct ZigCollector<'a> {
    source: &'a str,
    file: ExtractedFile,
    seen_edges: HashSet<(Option<usize>, EdgeKind, String, u32)>,
    import_file_aliases: HashMap<String, String>,
    stdlib_aliases: HashSet<String>,
}

/// Iterative pre-pass over container-level `variable_declaration`s so forward references
/// to bottom-of-file `@import("chunk.zig")` and `std.*` aliases resolve accurately.
fn collect_file_aliases(root: Node, source: &str) -> (HashMap<String, String>, HashSet<String>) {
    let mut import_file_aliases: HashMap<String, String> = HashMap::new();
    let mut stdlib_aliases: HashSet<String> = HashSet::new();
    stdlib_aliases.insert("std".to_string());
    stdlib_aliases.insert("builtin".to_string());

    // Store deferred `const alias = root.member` candidates to resolve one hop after all
    // `@import` bindings have been discovered (handles declaration order cleanly).
    let mut member_aliases: Vec<(String, String)> = Vec::new();
    let mut stack: Vec<(Node, usize)> = vec![(root, 0)];

    while let Some((node, depth)) = stack.pop() {
        if depth > MAX_AST_DEPTH {
            continue;
        }
        let mut cursor = node.walk();
        for child in node.children(&mut cursor) {
            match child.kind() {
                "variable_declaration" => {
                    let Some((_, name, rhs_opt)) = parse_var_decl(child, source) else {
                        continue;
                    };
                    let Some(rhs) = rhs_opt else {
                        continue;
                    };
                    if rhs.kind() == "builtin_function" {
                        if let Some((bname, first_arg)) = parse_builtin_first_string_arg(rhs, source)
                            && bname == "@import"
                        {
                            if matches!(first_arg.as_str(), "std" | "builtin") {
                                stdlib_aliases.insert(name);
                            } else if is_local_zig_import(&first_arg)
                                && let Some(stem) = zig_import_stem(&first_arg)
                            {
                                import_file_aliases.insert(name, stem);
                            }
                        }
                    } else if rhs.kind() == "field_expression" {
                        if let Some(root_ident) = root_field_ident(rhs, source) {
                            member_aliases.push((name, root_ident));
                        }
                    } else if is_container_node(rhs.kind()) && depth < MAX_AST_DEPTH {
                        stack.push((rhs, depth + 1));
                    }
                }
                "source_file"
                | "struct_declaration"
                | "union_declaration"
                | "opaque_declaration"
                | "enum_declaration" => {
                    if depth < MAX_AST_DEPTH {
                        stack.push((child, depth + 1));
                    }
                }
                _ => {}
            }
        }
    }

    // One-hop (iterated to fixed point with a small cap) propagation of stdlib member aliases.
    for _ in 0..4 {
        let mut changed = false;
        for (alias, root_ident) in &member_aliases {
            if stdlib_aliases.contains(root_ident) && stdlib_aliases.insert(alias.clone()) {
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    (import_file_aliases, stdlib_aliases)
}

impl<'a> ZigCollector<'a> {
    fn walk_iterative<'tree>(&mut self, root: Node<'tree>) {
        let mut stack = vec![WalkFrame {
            node: root,
            parent_symbol_index: None,
            scope_prefix: None,
            current_container: None,
            in_container: false,
            enclosing_callable_index: None,
            depth: 0,
            leading_doc: String::new(),
            collect_docs: true,
            is_else_branch: false,
        }];

        while let Some(frame) = stack.pop() {
            let WalkFrame {
                node,
                parent_symbol_index,
                scope_prefix,
                current_container,
                in_container,
                enclosing_callable_index,
                depth,
                leading_doc,
                collect_docs,
                is_else_branch,
            } = frame;

            if depth > MAX_AST_DEPTH {
                continue;
            }

            if collect_docs {
                self.push_children_with_docs(
                    &mut stack,
                    node,
                    parent_symbol_index,
                    scope_prefix,
                    current_container,
                    in_container,
                    enclosing_callable_index,
                    depth + 1,
                );
                continue;
            }

            match node.kind() {
                "function_declaration" => {
                    let Some(name_node) = node.child_by_field_name("name") else {
                        continue;
                    };
                    let Some(raw_name) = node_text(name_node, self.source) else {
                        continue;
                    };
                    let name = truncate_name(raw_name.trim());
                    if name.is_empty() {
                        continue;
                    }
                    let body = node.child_by_field_name("body");
                    let is_declaration = body.is_none();
                    let is_method = in_container && enclosing_callable_index.is_none();
                    let kind = if is_method {
                        SymbolKind::Method
                    } else {
                        SymbolKind::Function
                    };
                    let qualified_name = if is_method {
                        if let Some(owner) = current_container.as_deref() {
                            truncate_name(&format!("{owner}::{name}"))
                        } else {
                            name.clone()
                        }
                    } else {
                        truncate_name(&join_scope(scope_prefix.as_deref(), &name))
                    };
                    let signature = extract_signature(node, self.source, &['{', ';']);
                    let idx = self.push_symbol(
                        node,
                        parent_symbol_index,
                        kind,
                        name,
                        qualified_name,
                        signature,
                        leading_doc,
                        is_declaration,
                    );

                    if let Some(body_node) = body
                        && depth < MAX_AST_DEPTH
                    {
                        stack.push(WalkFrame {
                            node: body_node,
                            parent_symbol_index: Some(idx),
                            scope_prefix,
                            current_container,
                            in_container: false,
                            enclosing_callable_index: Some(idx),
                            depth: depth + 1,
                            leading_doc: String::new(),
                            collect_docs: false,
                            is_else_branch: false,
                        });
                    }
                }
                "variable_declaration" => {
                    if enclosing_callable_index.is_some() {
                        // Inside a function body: do not emit local variables, only walk RHS
                        // expressions so nested calls/@import/@embedFile are captured.
                        if depth < MAX_AST_DEPTH {
                            self.push_plain_children(
                                &mut stack,
                                node,
                                parent_symbol_index,
                                scope_prefix,
                                current_container,
                                false,
                                enclosing_callable_index,
                                depth + 1,
                            );
                        }
                        continue;
                    }

                    let Some((is_const, raw_name, rhs_opt)) = parse_var_decl(node, self.source)
                    else {
                        if depth < MAX_AST_DEPTH {
                            self.push_plain_children(
                                &mut stack,
                                node,
                                parent_symbol_index,
                                scope_prefix,
                                current_container,
                                in_container,
                                enclosing_callable_index,
                                depth + 1,
                            );
                        }
                        continue;
                    };

                    if let Some(rhs) = rhs_opt {
                        // Container declaration (`const Chunk = struct { ... };`)
                        if is_container_node(rhs.kind()) {
                            let name = truncate_name(&raw_name);
                            let qualified_name =
                                truncate_name(&join_scope(scope_prefix.as_deref(), &name));
                            let kind = if matches!(
                                rhs.kind(),
                                "enum_declaration" | "error_set_declaration"
                            ) {
                                SymbolKind::Enum
                            } else {
                                SymbolKind::Struct
                            };
                            let signature = extract_signature(node, self.source, &['{', ';']);
                            let idx = self.push_symbol(
                                node,
                                parent_symbol_index,
                                kind,
                                name,
                                qualified_name.clone(),
                                signature,
                                leading_doc,
                                false,
                            );
                            if depth < MAX_AST_DEPTH && rhs.kind() != "error_set_declaration" {
                                let q_rc: Rc<str> = Rc::from(qualified_name);
                                stack.push(WalkFrame {
                                    node: rhs,
                                    parent_symbol_index: Some(idx),
                                    scope_prefix: Some(Rc::clone(&q_rc)),
                                    current_container: Some(q_rc),
                                    in_container: true,
                                    enclosing_callable_index: None,
                                    depth: depth + 1,
                                    leading_doc: String::new(),
                                    collect_docs: true,
                                    is_else_branch: false,
                                });
                            }
                            continue;
                        }

                        // Bare `@import("...")` -> emit IncludesFile without noisy Const symbol.
                        if rhs.kind() == "builtin_function"
                            && let Some((bname, _)) = parse_builtin_name(rhs, self.source)
                            && bname == "@import"
                        {
                            self.handle_import_builtin(rhs);
                            continue;
                        }

                        // `@import("...").Member` -> emit IncludesFile (and walk RHS for nested calls).
                        if rhs.kind() == "field_expression"
                            && let Some(obj) = rhs.child_by_field_name("object")
                            && obj.kind() == "builtin_function"
                            && let Some((bname, _)) = parse_builtin_name(obj, self.source)
                            && bname == "@import"
                        {
                            self.handle_import_builtin(obj);
                            continue;
                        }
                    }

                    let name = truncate_name(&raw_name);
                    let qualified_name =
                        truncate_name(&join_scope(scope_prefix.as_deref(), &name));
                    let kind = if is_const {
                        SymbolKind::Const
                    } else {
                        SymbolKind::Static
                    };
                    let signature = extract_signature(node, self.source, &['=', ';']);
                    let idx = self.push_symbol(
                        node,
                        parent_symbol_index,
                        kind,
                        name,
                        qualified_name,
                        signature,
                        leading_doc,
                        false,
                    );
                    if let Some(rhs) = rhs_opt
                        && depth < MAX_AST_DEPTH
                    {
                        stack.push(WalkFrame {
                            node: rhs,
                            parent_symbol_index: Some(idx),
                            scope_prefix,
                            current_container,
                            in_container: false,
                            enclosing_callable_index: Some(idx),
                            depth: depth + 1,
                            leading_doc: String::new(),
                            collect_docs: false,
                            is_else_branch: false,
                        });
                    }
                }
                "test_declaration" => {
                    let label = extract_test_label(node, self.source);
                    let name = truncate_name(&if label.is_empty() {
                        "test".to_string()
                    } else {
                        format!("test {label}")
                    });
                    let qualified_name =
                        truncate_name(&join_scope(scope_prefix.as_deref(), &name));
                    let signature = extract_signature(node, self.source, &['{']);
                    let idx = self.push_symbol(
                        node,
                        parent_symbol_index,
                        SymbolKind::Function,
                        name,
                        qualified_name,
                        signature,
                        leading_doc,
                        false,
                    );
                    if depth < MAX_AST_DEPTH
                        && let Some(block) = find_child_by_kind(node, "block")
                    {
                        stack.push(WalkFrame {
                            node: block,
                            parent_symbol_index: Some(idx),
                            scope_prefix,
                            current_container,
                            in_container: false,
                            enclosing_callable_index: Some(idx),
                            depth: depth + 1,
                            leading_doc: String::new(),
                            collect_docs: false,
                            is_else_branch: false,
                        });
                    }
                }
                "using_namespace_declaration" | "comptime_declaration" => {
                    if depth < MAX_AST_DEPTH {
                        self.push_plain_children(
                            &mut stack,
                            node,
                            parent_symbol_index,
                            scope_prefix,
                            current_container,
                            in_container,
                            enclosing_callable_index,
                            depth + 1,
                        );
                    }
                }
                "return_expression" => {
                    // Generic type functions: `pub fn Box(comptime T: type) type { return struct { ... }; }`
                    if let Some(fn_idx) = enclosing_callable_index
                        && let Some(ret_expr) = find_returned_container(node)
                        && depth < MAX_AST_DEPTH
                    {
                        let fn_qname = self.file.symbols[fn_idx].qualified_name.clone();
                        let q_rc: Rc<str> = Rc::from(fn_qname);
                        stack.push(WalkFrame {
                            node: ret_expr,
                            parent_symbol_index: Some(fn_idx),
                            scope_prefix: Some(Rc::clone(&q_rc)),
                            current_container: Some(q_rc),
                            in_container: true,
                            enclosing_callable_index: None,
                            depth: depth + 1,
                            leading_doc: String::new(),
                            collect_docs: true,
                            is_else_branch: false,
                        });
                        continue;
                    }
                    if depth < MAX_AST_DEPTH {
                        self.push_plain_children(
                            &mut stack,
                            node,
                            parent_symbol_index,
                            scope_prefix,
                            current_container,
                            in_container,
                            enclosing_callable_index,
                            depth + 1,
                        );
                    }
                }
                "builtin_function" => {
                    if let Some((bname, args_node)) = parse_builtin_name(node, self.source) {
                        match bname {
                            "@import" => self.handle_import_builtin(node),
                            "@embedFile" | "@cInclude" => {
                                if let Some(path) = first_string_arg(args_node, self.source)
                                    && is_valid_include_path(&path)
                                {
                                    let line = node.start_position().row as u32 + 1;
                                    self.push_edge(
                                        enclosing_callable_index,
                                        path,
                                        EdgeKind::IncludesFile,
                                        line,
                                    );
                                }
                            }
                            "@call" => {
                                if let Some(callee_node) = nth_arg_expr(args_node, 1)
                                    && let Some(callee) = self.extract_callee(
                                        callee_node,
                                        current_container.as_deref(),
                                    )
                                {
                                    let line = node.start_position().row as u32 + 1;
                                    self.push_edge(
                                        enclosing_callable_index,
                                        callee,
                                        EdgeKind::Calls,
                                        line,
                                    );
                                }
                            }
                            _ => {}
                        }
                        if depth < MAX_AST_DEPTH {
                            self.push_plain_children(
                                &mut stack,
                                args_node,
                                parent_symbol_index,
                                scope_prefix,
                                current_container,
                                false,
                                enclosing_callable_index,
                                depth + 1,
                            );
                        }
                    }
                }
                "call_expression" => {
                    let func_node = node.child_by_field_name("function");
                    if let Some(fn_node) = func_node
                        && let Some(callee) =
                            self.extract_callee(fn_node, current_container.as_deref())
                    {
                        let line = node.start_position().row as u32 + 1;
                        self.push_edge(enclosing_callable_index, callee, EdgeKind::Calls, line);
                    }

                    if depth < MAX_AST_DEPTH {
                        // Walk arguments and receiver sub-expressions (e.g. `getWorld().update()`).
                        let mut cursor = node.walk();
                        let children: Vec<Node<'tree>> = node.children(&mut cursor).collect();
                        for child in children.into_iter().rev() {
                            if !child.is_named() {
                                continue;
                            }
                            if Some(child) == func_node {
                                // Only descend into `function` if it can contain inner calls
                                // (avoiding redundant walks on simple identifiers).
                                if matches!(
                                    child.kind(),
                                    "field_expression"
                                        | "call_expression"
                                        | "builtin_function"
                                        | "index_expression"
                                        | "parenthesized_expression"
                                        | "dereference_expression"
                                        | "null_coercion_expression"
                                ) {
                                    let target = if child.kind() == "field_expression" {
                                        child.child_by_field_name("object")
                                    } else {
                                        Some(child)
                                    };
                                    if let Some(sub) = target
                                        && !matches!(sub.kind(), "identifier" | "builtin_identifier")
                                    {
                                        stack.push(WalkFrame {
                                            node: sub,
                                            parent_symbol_index,
                                            scope_prefix: scope_prefix.clone(),
                                            current_container: current_container.clone(),
                                            in_container: false,
                                            enclosing_callable_index,
                                            depth: depth + 1,
                                            leading_doc: String::new(),
                                            collect_docs: false,
                                            is_else_branch: false,
                                        });
                                    }
                                }
                            } else {
                                stack.push(WalkFrame {
                                    node: child,
                                    parent_symbol_index,
                                    scope_prefix: scope_prefix.clone(),
                                    current_container: current_container.clone(),
                                    in_container: false,
                                    enclosing_callable_index,
                                    depth: depth + 1,
                                    leading_doc: String::new(),
                                    collect_docs: false,
                                    is_else_branch: false,
                                });
                            }
                        }
                    }
                }
                "else_clause" => {
                    if let Some(alt) = node.child_by_field_name("alternative") {
                        let next_depth = if matches!(alt.kind(), "if_statement" | "if_expression") {
                            depth
                        } else {
                            depth + 1
                        };
                        stack.push(WalkFrame {
                            node: alt,
                            parent_symbol_index,
                            scope_prefix,
                            current_container,
                            in_container: false,
                            enclosing_callable_index,
                            depth: next_depth,
                            leading_doc: String::new(),
                            collect_docs: false,
                            is_else_branch: matches!(alt.kind(), "if_statement" | "if_expression"),
                        });
                    }
                }
                "if_statement" => {
                    let next_depth = if is_else_branch { depth } else { depth + 1 };
                    let mut cursor = node.walk();
                    let children: Vec<Node<'tree>> = node.children(&mut cursor).collect();
                    for child in children.into_iter().rev() {
                        if !child.is_named() {
                            continue;
                        }
                        let child_depth = if child.kind() == "else_clause" {
                            depth
                        } else {
                            next_depth
                        };
                        if child_depth <= MAX_AST_DEPTH {
                            stack.push(WalkFrame {
                                node: child,
                                parent_symbol_index,
                                scope_prefix: scope_prefix.clone(),
                                current_container: current_container.clone(),
                                in_container: false,
                                enclosing_callable_index,
                                depth: child_depth,
                                leading_doc: String::new(),
                                collect_docs: false,
                                is_else_branch: false,
                            });
                        }
                    }
                }
                "if_expression" => {
                    let mut cursor = node.walk();
                    let children: Vec<Node<'tree>> = node.children(&mut cursor).collect();
                    let else_pos = children.iter().position(|c| c.kind() == "else");
                    for (i, child) in children.into_iter().enumerate().rev() {
                        if !child.is_named() {
                            continue;
                        }
                        let is_chained_else_if = else_pos.is_some_and(|ep| i > ep)
                            && child.kind() == "if_expression";
                        let child_depth = if is_chained_else_if {
                            depth
                        } else if is_else_branch {
                            depth
                        } else {
                            depth + 1
                        };
                        if child_depth <= MAX_AST_DEPTH {
                            stack.push(WalkFrame {
                                node: child,
                                parent_symbol_index,
                                scope_prefix: scope_prefix.clone(),
                                current_container: current_container.clone(),
                                in_container: false,
                                enclosing_callable_index,
                                depth: child_depth,
                                leading_doc: String::new(),
                                collect_docs: false,
                                is_else_branch: is_chained_else_if,
                            });
                        }
                    }
                }
                _ => {
                    if depth < MAX_AST_DEPTH {
                        self.push_plain_children(
                            &mut stack,
                            node,
                            parent_symbol_index,
                            scope_prefix,
                            current_container,
                            false,
                            enclosing_callable_index,
                            depth + 1,
                        );
                    }
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn push_children_with_docs<'tree>(
        &self,
        stack: &mut Vec<WalkFrame<'tree>>,
        container: Node<'tree>,
        parent_symbol_index: Option<usize>,
        scope_prefix: Option<Rc<str>>,
        current_container: Option<Rc<str>>,
        in_container: bool,
        enclosing_callable_index: Option<usize>,
        child_depth: usize,
    ) {
        if child_depth > MAX_AST_DEPTH {
            return;
        }
        let mut cursor = container.walk();
        let children: Vec<Node<'tree>> = container.children(&mut cursor).collect();
        let mut to_push: Vec<(Node<'tree>, String)> = Vec::new();
        for (i, &child) in children.iter().enumerate() {
            if !child.is_named() || child.kind() == "comment" {
                continue;
            }
            if matches!(
                child.kind(),
                "function_declaration"
                    | "variable_declaration"
                    | "test_declaration"
                    | "using_namespace_declaration"
                    | "comptime_declaration"
            ) {
                let doc = extract_doc_from_slice(&children, i, self.source);
                to_push.push((child, doc));
            }
        }
        for (child, doc) in to_push.into_iter().rev() {
            stack.push(WalkFrame {
                node: child,
                parent_symbol_index,
                scope_prefix: scope_prefix.clone(),
                current_container: current_container.clone(),
                in_container,
                enclosing_callable_index,
                depth: child_depth,
                leading_doc: doc,
                collect_docs: false,
                is_else_branch: false,
            });
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn push_plain_children<'tree>(
        &self,
        stack: &mut Vec<WalkFrame<'tree>>,
        parent: Node<'tree>,
        parent_symbol_index: Option<usize>,
        scope_prefix: Option<Rc<str>>,
        current_container: Option<Rc<str>>,
        in_container: bool,
        enclosing_callable_index: Option<usize>,
        child_depth: usize,
    ) {
        if child_depth > MAX_AST_DEPTH {
            return;
        }
        let mut cursor = parent.walk();
        let children: Vec<Node<'tree>> = parent.children(&mut cursor).collect();
        for child in children.into_iter().rev() {
            if !child.is_named() || child.kind() == "comment" {
                continue;
            }
            stack.push(WalkFrame {
                node: child,
                parent_symbol_index,
                scope_prefix: scope_prefix.clone(),
                current_container: current_container.clone(),
                in_container,
                enclosing_callable_index,
                depth: child_depth,
                leading_doc: String::new(),
                collect_docs: false,
                is_else_branch: false,
            });
        }
    }

    fn handle_import_builtin(&mut self, node: Node) {
        if let Some((bname, path)) = parse_builtin_first_string_arg(node, self.source)
            && bname == "@import"
            && is_local_zig_import(&path)
        {
            let line = node.start_position().row as u32 + 1;
            self.push_edge(None, path, EdgeKind::IncludesFile, line);
        }
    }

    fn extract_callee(&self, fn_node: Node, current_container: Option<&str>) -> Option<String> {
        match fn_node.kind() {
            "identifier" => {
                let ident = node_text(fn_node, self.source)?.trim();
                if ident.is_empty() || is_zig_keyword_or_type(ident) {
                    return None;
                }
                Some(truncate_name(ident))
            }
            "field_expression" => {
                let member_node = fn_node.child_by_field_name("member")?;
                let member = node_text(member_node, self.source)?.trim();
                if member.is_empty() {
                    return None;
                }
                let Some(obj) = fn_node.child_by_field_name("object") else {
                    return Some(truncate_name(member));
                };

                // Skip stdlib chains (`std.debug.print`, `mem.eql`, `builtin.os`, ...).
                if let Some(root_ident) = root_field_ident(obj, self.source)
                    && self.stdlib_aliases.contains(&root_ident)
                {
                    return None;
                }

                // `@This().helper()`
                if obj.kind() == "builtin_function"
                    && parse_builtin_name(obj, self.source).is_some_and(|(n, _)| n == "@This")
                {
                    return Some(match current_container {
                        Some(owner) => truncate_name(&format!("{owner}::{member}")),
                        None => truncate_name(member),
                    });
                }

                match obj.kind() {
                    "identifier" => {
                        let obj_name = node_text(obj, self.source)?.trim();
                        if matches!(obj_name, "self" | "this" | "Self") {
                            Some(match current_container {
                                Some(owner) => truncate_name(&format!("{owner}::{member}")),
                                None => truncate_name(member),
                            })
                        } else if let Some(stem) = self.import_file_aliases.get(obj_name) {
                            Some(truncate_name(&format!("{stem}::{member}")))
                        } else if obj_name.starts_with(|c: char| c.is_ascii_uppercase()) {
                            Some(truncate_name(&format!("{obj_name}::{member}")))
                        } else {
                            Some(truncate_name(member))
                        }
                    }
                    "field_expression" => {
                        let imm = obj
                            .child_by_field_name("member")
                            .and_then(|m| node_text(m, self.source))
                            .map(|s| s.trim())
                            .unwrap_or("");
                        if imm.starts_with(|c: char| c.is_ascii_uppercase()) {
                            Some(truncate_name(&format!("{imm}::{member}")))
                        } else {
                            Some(truncate_name(member))
                        }
                    }
                    _ => Some(truncate_name(member)),
                }
            }
            _ => None,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn push_symbol(
        &mut self,
        node: Node,
        parent_index: Option<usize>,
        kind: SymbolKind,
        name: String,
        qualified_name: String,
        signature: String,
        doc: String,
        is_declaration: bool,
    ) -> usize {
        let idx = self.file.symbols.len();
        self.file.symbols.push(ExtractedSymbol {
            parent_index,
            kind,
            name,
            qualified_name,
            signature,
            doc,
            start_line: node.start_position().row as u32 + 1,
            end_line: node.end_position().row as u32 + 1,
            is_declaration,
        });
        idx
    }

    fn push_edge(
        &mut self,
        src_symbol_index: Option<usize>,
        dst_name: String,
        kind: EdgeKind,
        line: u32,
    ) {
        let dst = truncate_name(&dst_name);
        if dst.is_empty() {
            return;
        }
        if self
            .seen_edges
            .insert((src_symbol_index, kind, dst.clone(), line))
        {
            self.file.edges.push(ExtractedEdge {
                src_symbol_index,
                dst_name: dst,
                kind,
                line,
                receiver: None,
            });
        }
    }
}

fn is_container_node(kind: &str) -> bool {
    matches!(
        kind,
        "struct_declaration"
            | "union_declaration"
            | "opaque_declaration"
            | "enum_declaration"
            | "error_set_declaration"
    )
}

fn find_returned_container(ret_node: Node) -> Option<Node> {
    let mut cursor = ret_node.walk();
    let mut curr = ret_node
        .children(&mut cursor)
        .find(|c| c.is_named() && c.kind() != "comment")?;
    for _ in 0..8 {
        if is_container_node(curr.kind()) && curr.kind() != "error_set_declaration" {
            return Some(curr);
        }
        if curr.kind() == "parenthesized_expression" {
            let mut c = curr.walk();
            curr = curr
                .children(&mut c)
                .find(|n| n.is_named() && n.kind() != "comment")?;
        } else {
            return None;
        }
    }
    None
}

/// Parses `[pub] [export|extern ...] [threadlocal] (const|var) <name> [: type] [= <rhs>];`.
/// Returns `(is_const, name, rhs_node)`.
fn parse_var_decl<'tree>(node: Node<'tree>, source: &str) -> Option<(bool, String, Option<Node<'tree>>)> {
    let mut is_const = true;
    let mut seen_kw = false;
    let mut name: Option<String> = None;
    let mut seen_eq = false;
    let mut rhs: Option<Node<'tree>> = None;

    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        let kind = child.kind();
        if !seen_kw {
            if kind == "const" {
                is_const = true;
                seen_kw = true;
            } else if kind == "var" {
                is_const = false;
                seen_kw = true;
            }
            continue;
        }
        if name.is_none() && kind == "identifier" {
            let raw = node_text(child, source)?.trim();
            if !raw.is_empty() {
                name = Some(raw.to_string());
            }
            continue;
        }
        if !seen_eq {
            if kind == "=" {
                seen_eq = true;
            }
            continue;
        }
        if child.is_named() && kind != "comment" {
            rhs = Some(child);
            break;
        }
    }

    Some((is_const, name?, rhs))
}

fn parse_builtin_name<'a, 'tree>(
    node: Node<'tree>,
    source: &'a str,
) -> Option<(&'a str, Node<'tree>)> {
    let mut cursor = node.walk();
    let mut name = None;
    let mut args = None;
    for child in node.children(&mut cursor) {
        match child.kind() {
            "builtin_identifier" => name = node_text(child, source).map(str::trim),
            "arguments" => args = Some(child),
            _ => {}
        }
    }
    Some((name?, args?))
}

fn parse_builtin_first_string_arg(node: Node, source: &str) -> Option<(String, String)> {
    let (bname, args) = parse_builtin_name(node, source)?;
    let arg = first_string_arg(args, source)?;
    Some((bname.to_string(), arg))
}

fn first_string_arg(args_node: Node, source: &str) -> Option<String> {
    let expr = nth_arg_expr(args_node, 0)?;
    if expr.kind() != "string" {
        return None;
    }
    let raw = node_text(expr, source)?;
    unquote_zig_string(raw)
}

fn nth_arg_expr(args_node: Node, target_idx: usize) -> Option<Node> {
    let mut cursor = args_node.walk();
    args_node
        .children(&mut cursor)
        .filter(|c| c.is_named() && c.kind() != "comment")
        .nth(target_idx)
}

fn unquote_zig_string(raw: &str) -> Option<String> {
    let inner = raw.strip_prefix('"')?.strip_suffix('"')?;
    if !inner.contains('\\') {
        return Some(inner.to_string());
    }
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            match chars.next()? {
                'n' => out.push('\n'),
                'r' => out.push('\r'),
                't' => out.push('\t'),
                '\\' => out.push('\\'),
                '"' => out.push('"'),
                '\'' => out.push('\''),
                other => {
                    out.push('\\');
                    out.push(other);
                }
            }
        } else {
            out.push(ch);
        }
    }
    Some(out)
}

fn is_valid_include_path(path: &str) -> bool {
    !path.is_empty()
        && path.chars().count() <= MAX_INCLUDE_PATH_CHARS
        && !path.chars().any(char::is_control)
}

fn is_local_zig_import(path: &str) -> bool {
    is_valid_include_path(path) && (strip_zig_ext(path).is_some() || path.contains('/'))
}

/// Uses `get` instead of direct byte slicing: the last 4 bytes may start inside a multi-byte char.
fn strip_zig_ext(path: &str) -> Option<&str> {
    let cut = path.len().checked_sub(4)?;
    path.get(cut..)?
        .eq_ignore_ascii_case(".zig")
        .then(|| &path[..cut])
}

fn zig_import_stem(path: &str) -> Option<String> {
    let fname = path.replace('\\', "/");
    let last = fname.rsplit('/').next().unwrap_or(&fname);
    let stem = strip_zig_ext(last).unwrap_or(last);
    if stem.is_empty() {
        None
    } else {
        Some(stem.to_string())
    }
}

fn root_field_ident(node: Node, source: &str) -> Option<String> {
    let mut cur = node;
    for _ in 0..32 {
        match cur.kind() {
            "identifier" => {
                let t = node_text(cur, source)?.trim();
                return (!t.is_empty()).then(|| t.to_string());
            }
            "field_expression" => {
                cur = cur.child_by_field_name("object")?;
            }
            _ => return None,
        }
    }
    None
}

fn extract_test_label(node: Node, source: &str) -> String {
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        match child.kind() {
            "string" => {
                if let Some(raw) = node_text(child, source)
                    && let Some(unq) = unquote_zig_string(raw)
                {
                    return unq;
                }
            }
            "identifier" => {
                if let Some(raw) = node_text(child, source) {
                    return raw.trim().to_string();
                }
            }
            "block" => break,
            _ => {}
        }
    }
    String::new()
}

fn find_child_by_kind<'a>(node: Node<'a>, kind: &str) -> Option<Node<'a>> {
    let mut cursor = node.walk();
    node.children(&mut cursor).find(|c| c.kind() == kind)
}

/// O(1)-indexed backward sibling scan over the already-collected `children` slice.
/// Accepts `///` and `//` doc comments within 1 line, ignoring container-level `//!` comments.
fn extract_doc_from_slice(children: &[Node], idx: usize, source: &str) -> String {
    let mut lines = Vec::new();
    let mut expected_row = children[idx].start_position().row;
    let mut j = idx;
    while j > 0 {
        j -= 1;
        let sib = children[j];
        let sib_end_row = sib.end_position().row;
        if expected_row > sib_end_row + 1 {
            break;
        }
        if sib.kind() == "comment" {
            let Some(text) = node_text(sib, source) else {
                break;
            };
            let trimmed = text.trim();
            if trimmed.starts_with("//!") {
                break;
            }
            let body = trimmed
                .strip_prefix("///")
                .or_else(|| trimmed.strip_prefix("//"))
                .unwrap_or(trimmed)
                .trim();
            lines.push(body.to_string());
            expected_row = sib.start_position().row;
        } else {
            break;
        }
    }
    lines.reverse();
    let joined = lines
        .into_iter()
        .filter(|l| !l.is_empty())
        .collect::<Vec<_>>()
        .join(" ");
    truncate_chars(&joined, 200)
}

fn extract_signature(node: Node, source: &str, stop_chars: &[char]) -> String {
    let start = node.start_byte();
    let end = node.end_byte().min(source.len());
    let raw = source.get(start..end).unwrap_or("");
    let cut = stop_chars
        .iter()
        .filter_map(|&ch| raw.find(ch))
        .min()
        .or_else(|| raw.find('\n'))
        .unwrap_or(raw.len());
    truncate_chars(&collapse_ws(&raw[..cut]), 140)
}

fn join_scope(scope: Option<&str>, name: &str) -> String {
    match scope {
        Some(prefix) if !prefix.is_empty() => format!("{prefix}::{name}"),
        _ => name.to_string(),
    }
}

fn node_text<'a>(node: Node, source: &'a str) -> Option<&'a str> {
    source.get(node.start_byte()..node.end_byte())
}

fn collapse_ws(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn truncate_chars(s: &str, max_chars: usize) -> String {
    if let Some((byte_idx, _)) = s.char_indices().nth(max_chars) {
        s[..byte_idx].to_string()
    } else {
        s.to_string()
    }
}

fn is_zig_keyword_or_type(ident: &str) -> bool {
    matches!(
        ident,
        "bool"
            | "f16"
            | "f32"
            | "f64"
            | "f128"
            | "void"
            | "type"
            | "anyerror"
            | "anyopaque"
            | "anytype"
            | "noreturn"
            | "isize"
            | "usize"
            | "comptime_int"
            | "comptime_float"
            | "true"
            | "false"
            | "null"
            | "undefined"
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extracts_zig_symbols_imports_embeds_generics_and_calls() {
        let src = r#"//! Module doc comment (must NOT attach to first item)

const std = @import("std");
const mem = std.mem;
const chunk_mod = @import("world/chunk.zig");
const shader_src = @embedFile("../shaders/voxel.frag");

extern fn glDrawArrays(mode: u32, first: i32, count: i32) void;

/// A voxel chunk container.
pub const Chunk = struct {
    data: [4096]u8,

    /// Initializes a blank chunk.
    pub fn init() Chunk {
        const self_ok = helper();
        _ = self_ok;
        std.debug.print("init {}\n", .{mem.eql(u8, "a", "b")});
        return Self.make_empty();
    }

    fn make_empty() Chunk {
        return .{ .data = [_]u8{0} ** 4096 };
    }

    pub fn format(self: Chunk) void {
        _ = self;
    }
};

pub const BlockKind = enum {
    air,
    stone,
};

pub const ChunkError = error{
    OutOfBounds,
};

pub fn Box(comptime T: type) type {
    return struct {
        value: T,

        pub fn unwrap(self: @This()) T {
            return self.value;
        }
    };
}

fn helper() bool {
    chunk_mod.flush();
    return later_mod.ping();
}

const later_mod = @import("net/later.zig");

pub fn main() void {
    const c = Chunk.init();
    c.format();
    @call(.auto, helper, .{});
    loadShader(@embedFile("../shaders/sky.vert"));
}

test "chunk initialization" {
    const c = Chunk.init();
    _ = c;
}
"#;

        let ex = ZigExtractor.extract(src).expect("zig extract should succeed");

        let chunk = ex
            .symbols
            .iter()
            .find(|s| s.kind == SymbolKind::Struct && s.name == "Chunk")
            .expect("Chunk struct");
        assert!(chunk.doc.contains("voxel chunk"));
        assert!(!chunk.doc.contains("Module doc"));

        let init = ex
            .symbols
            .iter()
            .find(|s| s.kind == SymbolKind::Method && s.qualified_name == "Chunk::init")
            .expect("Chunk::init method");
        assert!(init.doc.contains("Initializes"));
        assert!(!init.is_declaration);

        assert!(
            ex.symbols
                .iter()
                .any(|s| s.kind == SymbolKind::Enum && s.name == "BlockKind")
        );
        assert!(
            ex.symbols
                .iter()
                .any(|s| s.kind == SymbolKind::Enum && s.name == "ChunkError")
        );
        assert!(
            ex.symbols
                .iter()
                .any(|s| s.kind == SymbolKind::Method && s.qualified_name == "Box::unwrap")
        );
        assert!(
            ex.symbols
                .iter()
                .any(|s| s.kind == SymbolKind::Function && s.name == "glDrawArrays" && s.is_declaration)
        );
        assert!(
            ex.symbols
                .iter()
                .any(|s| s.kind == SymbolKind::Const && s.name == "shader_src")
        );
        let test_sym = ex
            .symbols
            .iter()
            .find(|s| s.name == "test chunk initialization")
            .expect("test declaration");
        assert!(test_sym.signature.starts_with("test "));

        // Module-doc `//!` must not attach to first declaration.
        assert!(
            !ex.symbols.iter().any(|s| s.doc.contains("Module doc")),
            "container doc leaked onto item"
        );

        // IncludesFile edges from @import and @embedFile (not std).
        let includes: Vec<&str> = ex
            .edges
            .iter()
            .filter(|e| e.kind == EdgeKind::IncludesFile)
            .map(|e| e.dst_name.as_str())
            .collect();
        assert!(includes.contains(&"world/chunk.zig"), "{includes:?}");
        assert!(includes.contains(&"net/later.zig"), "{includes:?}");
        assert!(includes.contains(&"../shaders/voxel.frag"), "{includes:?}");
        assert!(includes.contains(&"../shaders/sky.vert"), "{includes:?}");
        assert!(!includes.contains(&"std"), "{includes:?}");

        // Calls edges.
        let calls: Vec<&str> = ex
            .edges
            .iter()
            .filter(|e| e.kind == EdgeKind::Calls)
            .map(|e| e.dst_name.as_str())
            .collect();
        assert!(calls.contains(&"Chunk::make_empty"), "{calls:?}");
        assert!(calls.contains(&"Chunk::init"), "{calls:?}");
        assert!(calls.contains(&"chunk::flush"), "{calls:?}");
        assert!(calls.contains(&"later::ping"), "{calls:?}");
        assert!(calls.contains(&"loadShader"), "{calls:?}");
        assert!(calls.contains(&"helper"), "{calls:?}");
        assert!(
            !calls.iter().any(|c| c.contains("print") || c.contains("eql")),
            "std/mem alias calls should be filtered: {calls:?}"
        );
    }

    #[test]
    fn handles_deeply_nested_parens_and_long_else_if_chain() {
        let depth = 8_000;
        let mut nested = String::with_capacity(depth * 2 + 64);
        nested.push_str("fn deep() usize { return ");
        for _ in 0..depth {
            nested.push('(');
        }
        nested.push('1');
        for _ in 0..depth {
            nested.push(')');
        }
        nested.push_str("; }\n");

        let ex = ZigExtractor.extract(&nested).expect("nested parens");
        assert!(ex.symbols.iter().any(|s| s.name == "deep"));

        let mut chain = String::from("fn branch(x: usize) void {\n    if (x == 0) { a0(); }");
        for i in 1..2_000 {
            chain.push_str(&format!(" else if (x == {i}) {{ a{i}(); }}"));
        }
        chain.push_str(" else { tail_call(); }\n}\n");

        let ex2 = ZigExtractor.extract(&chain).expect("long else-if chain");
        assert!(
            ex2.edges
                .iter()
                .any(|e| e.kind == EdgeKind::Calls && e.dst_name == "tail_call"),
            "trailing else branch call must be extracted"
        );
    }

    #[test]
    fn multibyte_import_paths_do_not_panic() {
        let src = r#"
const a = @import("aé€");
const b = @import("dir/aé€");
const c = @import("é.zig");
pub fn use_c() void {
    c.ping();
}
"#;
        let ex = ZigExtractor.extract(src).expect("UTF-8 import paths must not panic");
        let includes: Vec<&str> = ex
            .edges
            .iter()
            .filter(|e| e.kind == EdgeKind::IncludesFile)
            .map(|e| e.dst_name.as_str())
            .collect();
        assert!(includes.contains(&"dir/aé€"), "{includes:?}");
        assert!(includes.contains(&"é.zig"), "{includes:?}");
        assert!(!includes.contains(&"aé€"), "{includes:?}");
        assert!(
            ex.edges
                .iter()
                .any(|e| e.kind == EdgeKind::Calls && e.dst_name == "é::ping"),
            "UTF-8 file stem alias call expected: {:?}",
            ex.edges
        );
    }
}
