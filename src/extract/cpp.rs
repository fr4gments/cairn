use std::collections::HashSet;
use std::rc::Rc;

use anyhow::{Context, Result};
use tree_sitter::{Node, Parser};

use crate::extract::cpp_scope::CppScopes;
use crate::extract::{EdgeKey, LanguageExtractor, parse_with_timeout, truncate_name};
use crate::model::{EdgeKind, ExtractedEdge, ExtractedFile, ExtractedSymbol, Language, SymbolKind};

pub struct CppExtractor;

impl LanguageExtractor for CppExtractor {
    fn language(&self) -> Language {
        Language::Cpp
    }

    fn extract(&self, source: &str) -> Result<ExtractedFile> {
        let mut parser = Parser::new();
        parser
            .set_language(&tree_sitter_cpp::LANGUAGE.into())
            .context("failed to load C++ tree-sitter grammar")?;

        let tree = parse_with_timeout(&mut parser, source, "C++")?;

        let mut collector = CppCollector {
            source,
            file: ExtractedFile::default(),
            seen_edges: HashSet::new(),
            scopes: CppScopes::collect(tree.root_node(), source),
        };
        collector.walk_iterative(tree.root_node());
        collector.file.types = collector.scopes.types;
        Ok(collector.file)
    }
}

const MAX_AST_DEPTH: usize = 512;

struct WalkFrame<'tree> {
    node: Node<'tree>,
    parent_symbol_index: Option<usize>,
    scope_prefix: Option<Rc<str>>,
    current_class: Option<Rc<str>>,
    in_class_body: bool,
    enclosing_callable_index: Option<usize>,
    outer_span_node: Option<Node<'tree>>,
    depth: usize,
    leading_doc: String,
}

struct CppCollector<'a, 'tree> {
    source: &'a str,
    file: ExtractedFile,
    seen_edges: HashSet<EdgeKey>,
    scopes: CppScopes<'tree, 'a>,
}

impl<'a, 'tree> CppCollector<'a, 'tree> {
    /// Iterative AST traversal backed by an explicit heap stack with a strict depth cap
    /// and O(1) slice-based comment lookup (avoiding O(depth) `prev_sibling()` calls).
    fn walk_iterative(&mut self, root: Node<'tree>) {
        let mut stack = vec![WalkFrame {
            node: root,
            parent_symbol_index: None,
            scope_prefix: None,
            current_class: None,
            in_class_body: false,
            enclosing_callable_index: None,
            outer_span_node: None,
            depth: 0,
            leading_doc: String::new(),
        }];

        while let Some(frame) = stack.pop() {
            let WalkFrame {
                node,
                parent_symbol_index,
                scope_prefix,
                current_class,
                in_class_body,
                enclosing_callable_index,
                outer_span_node,
                depth,
                leading_doc,
            } = frame;

            if depth > MAX_AST_DEPTH {
                continue;
            }

            match node.kind() {
                "template_declaration" => {
                    if depth < MAX_AST_DEPTH {
                        let span_node = outer_span_node.unwrap_or(node);
                        let mut cursor = node.walk();
                        let children: Vec<Node<'tree>> = node.named_children(&mut cursor).collect();
                        for child in children.into_iter().rev() {
                            if child.kind() == "template_parameter_list" {
                                continue;
                            }
                            stack.push(WalkFrame {
                                node: child,
                                parent_symbol_index,
                                scope_prefix: scope_prefix.clone(),
                                current_class: current_class.clone(),
                                in_class_body,
                                enclosing_callable_index,
                                outer_span_node: Some(span_node),
                                depth: depth + 1,
                                leading_doc: leading_doc.clone(),
                            });
                        }
                    }
                    continue;
                }
                "namespace_definition" => {
                    let ns_name = node
                        .child_by_field_name("name")
                        .and_then(|n| self.node_text(n))
                        .map(|s| s.trim().trim_start_matches("::").to_string())
                        .filter(|s| !s.is_empty());
                    let (new_parent, new_scope) = if let Some(name) = ns_name {
                        let qualified = truncate_name(&join_scope(scope_prefix.as_deref(), &name));
                        let signature = extract_header_signature(outer_span_node.unwrap_or(node), self.source);
                        let idx = self.push_symbol(
                            outer_span_node.unwrap_or(node),
                            parent_symbol_index,
                            SymbolKind::Module,
                            name,
                            qualified.clone(),
                            signature,
                            leading_doc,
                            false,
                        );
                        (Some(idx), Some(Rc::from(qualified)))
                    } else {
                        (parent_symbol_index, scope_prefix)
                    };
                    if depth < MAX_AST_DEPTH
                        && let Some(body) = node.child_by_field_name("body")
                    {
                        self.push_children_with_docs(
                            &mut stack,
                            body,
                            new_parent,
                            new_scope,
                            current_class,
                            false,
                            enclosing_callable_index,
                            depth + 1,
                        );
                    }
                    continue;
                }
                "class_specifier" | "struct_specifier" | "union_specifier" => {
                    let Some(body) = node.child_by_field_name("body") else {
                        // Forward declaration or type reference without definition body.
                        continue;
                    };
                    let Some(name_node) = node.child_by_field_name("name") else {
                        continue;
                    };
                    let Some(raw_name) = self.node_text(name_node) else {
                        continue;
                    };
                    let name = strip_template_args(&raw_name);
                    if name.is_empty() {
                        continue;
                    }
                    let kind = if node.kind() == "class_specifier" {
                        SymbolKind::Class
                    } else {
                        SymbolKind::Struct
                    };
                    let span_node = outer_span_node.unwrap_or(node);
                    let qualified_name =
                        truncate_name(&join_scope(scope_prefix.as_deref(), &name));
                    let signature = extract_header_signature(span_node, self.source);
                    let idx = self.push_symbol(
                        span_node,
                        parent_symbol_index,
                        kind,
                        name.clone(),
                        qualified_name.clone(),
                        signature,
                        leading_doc,
                        false,
                    );
                    if depth < MAX_AST_DEPTH {
                        let q_rc: Rc<str> = Rc::from(qualified_name);
                        self.push_children_with_docs(
                            &mut stack,
                            body,
                            Some(idx),
                            Some(Rc::clone(&q_rc)),
                            Some(q_rc),
                            true,
                            None,
                            depth + 1,
                        );
                    }
                    continue;
                }
                "enum_specifier" => {
                    if node.child_by_field_name("body").is_none() {
                        continue;
                    }
                    if let Some(name_node) = node.child_by_field_name("name")
                        && let Some(raw_name) = self.node_text(name_node)
                    {
                        let name = raw_name.trim().to_string();
                        if !name.is_empty() {
                            let span_node = outer_span_node.unwrap_or(node);
                            let qualified_name = join_scope(scope_prefix.as_deref(), &name);
                            let signature = extract_header_signature(span_node, self.source);
                            self.push_symbol(
                                span_node,
                                parent_symbol_index,
                                SymbolKind::Enum,
                                name,
                                qualified_name,
                                signature,
                                leading_doc,
                                false,
                            );
                        }
                    }
                    continue;
                }
                "function_definition" => {
                    let Some(decl) = node.child_by_field_name("declarator") else {
                        continue;
                    };
                    let Some((name, qualifier)) = extract_declarator_name(decl, self.source) else {
                        continue;
                    };
                    let span_node = outer_span_node.unwrap_or(node);
                    let signature = extract_header_signature(span_node, self.source);

                    let (kind, qualified_name, body_class) = if let Some(qual) = qualifier {
                        let clean_qual = strip_template_args(&qual)
                            .trim_start_matches("::")
                            .to_string();
                        let full_qual = if clean_qual.is_empty() {
                            join_scope(scope_prefix.as_deref(), &name)
                        } else {
                            let owner = join_scope(scope_prefix.as_deref(), &clean_qual);
                            format!("{owner}::{name}")
                        };
                        let owner_class = if clean_qual.is_empty() {
                            current_class.clone()
                        } else {
                            Some(Rc::from(truncate_name(&join_scope(
                                scope_prefix.as_deref(),
                                &clean_qual,
                            ))))
                        };
                        (SymbolKind::Method, full_qual, owner_class)
                    } else if in_class_body && enclosing_callable_index.is_none() {
                        let owner = current_class
                            .as_deref()
                            .or(scope_prefix.as_deref())
                            .unwrap_or("");
                        let full_qual = if owner.is_empty() {
                            name.clone()
                        } else {
                            format!("{owner}::{name}")
                        };
                        (SymbolKind::Method, full_qual, current_class.clone())
                    } else {
                        (
                            SymbolKind::Function,
                            join_scope(scope_prefix.as_deref(), &name),
                            current_class.clone(),
                        )
                    };

                    let idx = self.push_symbol(
                        span_node,
                        parent_symbol_index,
                        kind,
                        name,
                        qualified_name,
                        signature,
                        leading_doc,
                        false,
                    );

                    if depth < MAX_AST_DEPTH {
                        // Push body first so member initializer lists run before it in LIFO order.
                        if let Some(body) = node.child_by_field_name("body") {
                            stack.push(WalkFrame {
                                node: body,
                                parent_symbol_index: Some(idx),
                                scope_prefix: scope_prefix.clone(),
                                current_class: body_class.clone(),
                                in_class_body: false,
                                enclosing_callable_index: Some(idx),
                                outer_span_node: None,
                                depth: depth + 1,
                                leading_doc: String::new(),
                            });
                        }
                        let mut cursor = node.walk();
                        for child in node.named_children(&mut cursor) {
                            if child.kind() == "field_initializer_list" {
                                stack.push(WalkFrame {
                                    node: child,
                                    parent_symbol_index: Some(idx),
                                    scope_prefix: scope_prefix.clone(),
                                    current_class: body_class.clone(),
                                    in_class_body: false,
                                    enclosing_callable_index: Some(idx),
                                    outer_span_node: None,
                                    depth: depth + 1,
                                    leading_doc: String::new(),
                                });
                            }
                        }
                    }
                    continue;
                }
                "field_declaration" => {
                    if in_class_body
                        && enclosing_callable_index.is_none()
                        && let Some(decl) = node.child_by_field_name("declarator")
                        && has_function_declarator(decl)
                        && let Some((name, _)) = extract_declarator_name(decl, self.source)
                    {
                        let span_node = outer_span_node.unwrap_or(node);
                        let owner = current_class
                            .as_deref()
                            .or(scope_prefix.as_deref())
                            .unwrap_or("");
                        let qualified_name = if owner.is_empty() {
                            name.clone()
                        } else {
                            format!("{owner}::{name}")
                        };
                        let signature = collapse_truncate(self.node_raw(span_node), 160);
                        self.push_symbol(
                            span_node,
                            parent_symbol_index,
                            SymbolKind::Method,
                            name,
                            qualified_name,
                            signature,
                            leading_doc,
                            true,
                        );
                        continue;
                    }
                    // Also handle nested class/struct/enum definitions inside fields.
                }
                "declaration" => {
                    if enclosing_callable_index.is_none()
                        && let Some(decl) = node.child_by_field_name("declarator")
                        && has_function_declarator(decl)
                        && let Some((name, qualifier)) = extract_declarator_name(decl, self.source)
                    {
                        let span_node = outer_span_node.unwrap_or(node);
                        let (kind, qualified_name) = if let Some(qual) = qualifier {
                            let clean_qual = strip_template_args(&qual)
                                .trim_start_matches("::")
                                .to_string();
                            let owner = join_scope(scope_prefix.as_deref(), &clean_qual);
                            (SymbolKind::Method, format!("{owner}::{name}"))
                        } else if in_class_body {
                            let owner = current_class
                                .as_deref()
                                .or(scope_prefix.as_deref())
                                .unwrap_or("");
                            let qn = if owner.is_empty() {
                                name.clone()
                            } else {
                                format!("{owner}::{name}")
                            };
                            (SymbolKind::Method, qn)
                        } else {
                            (
                                SymbolKind::Function,
                                join_scope(scope_prefix.as_deref(), &name),
                            )
                        };
                        let signature = collapse_truncate(self.node_raw(span_node), 160);
                        self.push_symbol(
                            span_node,
                            parent_symbol_index,
                            kind,
                            name,
                            qualified_name,
                            signature,
                            leading_doc,
                            true,
                        );
                        continue;
                    }
                }
                "alias_declaration" => {
                    if let Some(name_node) = node.child_by_field_name("name")
                        && let Some(name) = self.node_text(name_node)
                    {
                        let span_node = outer_span_node.unwrap_or(node);
                        let qualified_name = join_scope(scope_prefix.as_deref(), &name);
                        let signature = collapse_truncate(self.node_raw(span_node), 160);
                        self.push_symbol(
                            span_node,
                            parent_symbol_index,
                            SymbolKind::TypeAlias,
                            name,
                            qualified_name,
                            signature,
                            leading_doc,
                            false,
                        );
                    }
                    continue;
                }
                "type_definition" => {
                    if let Some(decl) = node.child_by_field_name("declarator")
                        && let Some((name, _)) = extract_declarator_name(decl, self.source)
                    {
                        let span_node = outer_span_node.unwrap_or(node);
                        let qualified_name = join_scope(scope_prefix.as_deref(), &name);
                        let signature = collapse_truncate(self.node_raw(span_node), 160);
                        self.push_symbol(
                            span_node,
                            parent_symbol_index,
                            SymbolKind::TypeAlias,
                            name,
                            qualified_name,
                            signature,
                            leading_doc,
                            false,
                        );
                    }
                    continue;
                }
                "preproc_def" => {
                    if let Some(name_node) = node.child_by_field_name("name")
                        && let Some(name) = self.node_text(name_node)
                    {
                        let signature = collapse_truncate(self.node_raw(node), 160);
                        self.push_symbol(
                            node,
                            parent_symbol_index,
                            SymbolKind::Const,
                            name.clone(),
                            name,
                            signature,
                            leading_doc,
                            false,
                        );
                    }
                    continue;
                }
                "preproc_function_def" => {
                    if let Some(name_node) = node.child_by_field_name("name")
                        && let Some(name) = self.node_text(name_node)
                    {
                        let signature = collapse_truncate(self.node_raw(node), 160);
                        self.push_symbol(
                            node,
                            parent_symbol_index,
                            SymbolKind::Macro,
                            name.clone(),
                            name,
                            signature,
                            leading_doc,
                            false,
                        );
                    }
                    continue;
                }
                "preproc_include" => {
                    if let Some(path_node) = node.child_by_field_name("path")
                        && let Some(raw) = self.node_text(path_node)
                    {
                        let line = node.start_position().row as u32 + 1;
                        if path_node.kind() == "string_literal" {
                            let target = raw.trim().trim_matches('"').to_string();
                            if !target.is_empty() {
                                self.push_edge(
                                    enclosing_callable_index,
                                    target,
                                    EdgeKind::IncludesFile,
                                    line,
                                    None,
                                );
                            }
                        } else if path_node.kind() == "system_lib_string" {
                            let target = raw
                                .trim()
                                .trim_start_matches('<')
                                .trim_end_matches('>')
                                .to_string();
                            if !target.is_empty() {
                                self.push_edge(
                                    enclosing_callable_index,
                                    target,
                                    EdgeKind::Imports,
                                    line,
                                    None,
                                );
                            }
                        }
                    }
                    continue;
                }
                "call_expression" => {
                    if let Some(callee) = node.child_by_field_name("function")
                        && let Some(target) =
                            extract_callee_name(callee, current_class.as_deref(), self.source)
                        && !is_stdlib_noise(&target)
                    {
                        let line = node.start_position().row as u32 + 1;
                        let scope = current_class.as_deref().or(scope_prefix.as_deref());
                        let receiver = self.scopes.callee_receiver(callee, scope.unwrap_or(""));
                        self.push_edge(
                            enclosing_callable_index,
                            target,
                            EdgeKind::Calls,
                            line,
                            receiver,
                        );
                    }
                    // Always continue walking children so nested/chained calls are extracted.
                }
                "if_statement" => {
                    // Do not increment depth on `if -> else_clause` so long `else if` chains stay flat.
                    let mut cursor = node.walk();
                    let children: Vec<Node<'tree>> = node.named_children(&mut cursor).collect();
                    for child in children.into_iter().rev() {
                        let next_depth = if child.kind() == "else_clause" {
                            depth
                        } else {
                            depth + 1
                        };
                        if next_depth <= MAX_AST_DEPTH {
                            stack.push(WalkFrame {
                                node: child,
                                parent_symbol_index,
                                scope_prefix: scope_prefix.clone(),
                                current_class: current_class.clone(),
                                in_class_body,
                                enclosing_callable_index,
                                outer_span_node: None,
                                depth: next_depth,
                                leading_doc: String::new(),
                            });
                        }
                    }
                    continue;
                }
                "else_clause" => {
                    // Do not increment depth on `else if` chains so long chains never drop calls.
                    let mut cursor = node.walk();
                    let children: Vec<Node<'tree>> = node.named_children(&mut cursor).collect();
                    for child in children.into_iter().rev() {
                        let next_depth = if child.kind() == "if_statement" {
                            depth
                        } else {
                            depth + 1
                        };
                        if next_depth <= MAX_AST_DEPTH {
                            stack.push(WalkFrame {
                                node: child,
                                parent_symbol_index,
                                scope_prefix: scope_prefix.clone(),
                                current_class: current_class.clone(),
                                in_class_body,
                                enclosing_callable_index,
                                outer_span_node: None,
                                depth: next_depth,
                                leading_doc: String::new(),
                            });
                        }
                    }
                    continue;
                }
                "access_specifier" | "comment" => continue,
                "field_declaration_list" | "translation_unit" | "compound_statement"
                | "declaration_list" => {
                    if depth < MAX_AST_DEPTH {
                        self.push_children_with_docs(
                            &mut stack,
                            node,
                            parent_symbol_index,
                            scope_prefix,
                            current_class,
                            in_class_body,
                            enclosing_callable_index,
                            depth + 1,
                        );
                    }
                    continue;
                }
                _ => {}
            }

            if depth < MAX_AST_DEPTH {
                let mut cursor = node.walk();
                let children: Vec<Node<'tree>> = node.named_children(&mut cursor).collect();
                for child in children.into_iter().rev() {
                    stack.push(WalkFrame {
                        node: child,
                        parent_symbol_index,
                        scope_prefix: scope_prefix.clone(),
                        current_class: current_class.clone(),
                        in_class_body,
                        enclosing_callable_index,
                        outer_span_node: None,
                        depth: depth + 1,
                        leading_doc: String::new(),
                    });
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn push_children_with_docs(
        &self,
        stack: &mut Vec<WalkFrame<'tree>>,
        container: Node<'tree>,
        parent_symbol_index: Option<usize>,
        scope_prefix: Option<Rc<str>>,
        current_class: Option<Rc<str>>,
        in_class_body: bool,
        enclosing_callable_index: Option<usize>,
        next_depth: usize,
    ) {
        let mut cursor = container.walk();
        let children: Vec<Node<'tree>> = container.named_children(&mut cursor).collect();
        let mut docs: Vec<String> = Vec::with_capacity(children.len());
        let mut doc_acc: Vec<String> = Vec::new();
        let mut prev_end_row: Option<usize> = None;

        for child in &children {
            if child.kind() == "comment" {
                let start_row = child.start_position().row;
                if let Some(end_r) = prev_end_row
                    && start_row > end_r + 1
                {
                    doc_acc.clear();
                }
                let txt = clean_comment(self.node_raw(*child));
                if !txt.is_empty() {
                    doc_acc.push(txt);
                }
                prev_end_row = Some(child.end_position().row);
                docs.push(String::new());
            } else {
                let start_row = child.start_position().row;
                let doc = if let Some(end_r) = prev_end_row
                    && start_row <= end_r + 1
                {
                    collapse_truncate(&doc_acc.join(" "), 240)
                } else {
                    String::new()
                };
                doc_acc.clear();
                prev_end_row = None;
                docs.push(doc);
            }
        }

        for (child, doc) in children.into_iter().zip(docs).rev() {
            if child.kind() == "comment" {
                continue;
            }
            stack.push(WalkFrame {
                node: child,
                parent_symbol_index,
                scope_prefix: scope_prefix.clone(),
                current_class: current_class.clone(),
                in_class_body,
                enclosing_callable_index,
                outer_span_node: None,
                depth: next_depth,
                leading_doc: doc,
            });
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn push_symbol(
        &mut self,
        node: Node<'_>,
        parent_index: Option<usize>,
        kind: SymbolKind,
        name: String,
        qualified_name: String,
        signature: String,
        doc: String,
        is_declaration: bool,
    ) -> usize {
        let name = truncate_name(&name);
        let qualified_name = truncate_name(&qualified_name);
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
        src: Option<usize>,
        dst_name: String,
        kind: EdgeKind,
        line: u32,
        receiver: Option<String>,
    ) {
        let key = (src, kind, dst_name.clone(), line, receiver.clone());
        if self.seen_edges.insert(key) {
            self.file.edges.push(ExtractedEdge {
                src_symbol_index: src,
                dst_name,
                kind,
                line,
                receiver,
            });
        }
    }

    fn node_raw(&self, node: Node<'_>) -> &'a str {
        node.utf8_text(self.source.as_bytes()).unwrap_or("")
    }

    fn node_text(&self, node: Node<'_>) -> Option<String> {
        let s = node.utf8_text(self.source.as_bytes()).ok()?.trim();
        if s.is_empty() {
            None
        } else {
            Some(s.to_string())
        }
    }
}

fn join_scope(prefix: Option<&str>, name: &str) -> String {
    match prefix {
        Some(p) if !p.is_empty() => format!("{p}::{name}"),
        _ => name.to_string(),
    }
}

/// What a declarator applies to: `at()` in `&at()`.
pub(super) fn inner_declarator(node: Node<'_>) -> Option<Node<'_>> {
    node.child_by_field_name("declarator").or_else(|| {
        // The grammar gives no field name to this one.
        let is_wrapper = matches!(
            node.kind(),
            "reference_declarator" | "parenthesized_declarator" | "attributed_declarator"
        );
        let mut cursor = node.walk();
        node.named_children(&mut cursor).find(|child| {
            let kind = child.kind();
            is_wrapper
                && (kind.ends_with("declarator")
                    || kind.ends_with("identifier")
                    || matches!(kind, "operator_name" | "destructor_name" | "template_function"))
        })
    })
}

/// Whether this declares a function, unlike `int (*callback)(int)`, which is a variable.
fn has_function_declarator(mut node: Node<'_>) -> bool {
    let mut is_function = false;
    for _ in 0..32 {
        is_function = match node.kind() {
            "function_declarator" => true,
            // What a function returns is written around it: `int (*make())(int)`.
            "pointer_declarator" | "reference_declarator" | "array_declarator" => false,
            "parenthesized_declarator" | "attributed_declarator" => is_function,
            // `void (Motion::*method)(int)`
            "qualified_identifier" => {
                let name = node.child_by_field_name("name");
                return is_function && name.is_none_or(|n| n.kind() != "pointer_type_declarator");
            }
            _ => return is_function,
        };
        match inner_declarator(node) {
            Some(inner) => node = inner,
            None => return is_function,
        }
    }
    false
}

/// Iteratively unwraps C++ declarators returning `(base_name, optional_qualifier)`.
pub(super) fn extract_declarator_name(
    mut node: Node<'_>,
    source: &str,
) -> Option<(String, Option<String>)> {
    let text = |node: Node<'_>| node.utf8_text(source.as_bytes()).ok().map(str::trim);
    // `a`, then `Motion`, for `a::Motion::at`.
    let mut scopes: Vec<String> = Vec::new();
    for _ in 0..32 {
        let name = match node.kind() {
            "function_declarator"
            | "pointer_declarator"
            | "reference_declarator"
            | "parenthesized_declarator"
            | "attributed_declarator"
            | "array_declarator" => {
                node = inner_declarator(node)?;
                continue;
            }
            "qualified_identifier" => {
                if let Some(scope) = node.child_by_field_name("scope").and_then(text) {
                    scopes.push(scope.trim_matches(':').to_string());
                }
                node = node.child_by_field_name("name")?;
                continue;
            }
            "template_function" => text(node.child_by_field_name("name")?)?.to_string(),
            "template_type" => strip_template_args(text(node)?),
            "identifier" | "field_identifier" | "type_identifier" | "destructor_name"
            | "operator_name" => text(node)?.to_string(),
            // `operator bool() const`
            "operator_cast" => {
                let written = text(node)?.split('(').next()?;
                written.split_whitespace().collect::<Vec<_>>().join(" ")
            }
            _ => return None,
        };
        scopes.retain(|scope| !scope.is_empty());
        let scope = (!scopes.is_empty()).then(|| scopes.join("::"));
        return (!name.is_empty()).then_some((name, scope));
    }
    None
}

fn extract_callee_name(
    callee: Node<'_>,
    current_class: Option<&str>,
    source: &str,
) -> Option<String> {
    let bytes = source.as_bytes();
    match callee.kind() {
        "identifier" => {
            let s = callee.utf8_text(bytes).ok()?.trim();
            (!s.is_empty()).then(|| s.to_string())
        }
        "template_function" => {
            let name = callee.child_by_field_name("name")?;
            let s = name.utf8_text(bytes).ok()?.trim();
            (!s.is_empty()).then(|| s.to_string())
        }
        "qualified_identifier" => {
            let raw = callee.utf8_text(bytes).ok()?.trim();
            let stripped = raw.trim_start_matches("::");
            let clean = strip_template_args(stripped);
            (!clean.is_empty()).then_some(clean)
        }
        "field_expression" => {
            let field = callee.child_by_field_name("field")?;
            let field_txt = if field.kind() == "template_method" {
                field
                    .child_by_field_name("name")
                    .and_then(|n| n.utf8_text(bytes).ok())
                    .unwrap_or("")
                    .trim()
            } else {
                field.utf8_text(bytes).ok()?.trim()
            };
            if field_txt.is_empty() {
                return None;
            }
            let arg_txt = callee
                .child_by_field_name("argument")
                .and_then(|a| a.utf8_text(bytes).ok())
                .map(str::trim);
            if arg_txt == Some("this")
                && let Some(cls) = current_class
            {
                return Some(format!("{cls}::{field_txt}"));
            }
            Some(field_txt.to_string())
        }
        _ => None,
    }
}

pub(super) fn strip_template_args(s: &str) -> String {
    let mut parts_out: Vec<String> = Vec::new();
    let mut depth = 0usize;
    let mut cur = String::new();
    let bytes = s.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if depth == 0 && bytes[i..].starts_with(b"::") {
            parts_out.push(cur.clone());
            cur.clear();
            i += 2;
            continue;
        }
        let ch = s[i..].chars().next().unwrap();
        let ch_len = ch.len_utf8();
        if ch == '<' {
            // Preserve operator names like operator<, operator<<, operator<=, operator<=>.
            if cur.starts_with("operator") {
                cur.push(ch);
            } else {
                depth += 1;
            }
        } else if ch == '>' {
            if depth > 0 {
                depth -= 1;
            } else if cur.starts_with("operator") {
                cur.push(ch);
            }
        } else if depth == 0 && !ch.is_whitespace() {
            cur.push(ch);
        }
        i += ch_len;
    }
    parts_out.push(cur);
    parts_out.join("::")
}

fn is_stdlib_noise(name: &str) -> bool {
    if name.starts_with("std::") {
        return true;
    }
    matches!(
        name,
        "printf"
            | "fprintf"
            | "sprintf"
            | "snprintf"
            | "malloc"
            | "calloc"
            | "realloc"
            | "free"
            | "memcpy"
            | "memmove"
            | "memset"
            | "memcmp"
            | "strlen"
            | "strcmp"
            | "strncmp"
            | "strcpy"
            | "strncpy"
            | "assert"
            | "static_assert"
            | "exit"
            | "abort"
    )
}

fn extract_header_signature(node: Node<'_>, source: &str) -> String {
    let raw = node.utf8_text(source.as_bytes()).unwrap_or("");
    let header = raw.split('{').next().unwrap_or(raw);
    collapse_truncate(header, 160)
}

fn clean_comment(raw: &str) -> String {
    raw.lines()
        .map(|l| {
            let t = l.trim();
            t.strip_prefix("///")
                .or_else(|| t.strip_prefix("//!"))
                .or_else(|| t.strip_prefix("//"))
                .or_else(|| t.strip_prefix("/**"))
                .or_else(|| t.strip_prefix("/*"))
                .or_else(|| t.strip_prefix('*'))
                .unwrap_or(t)
                .trim_end_matches("*/")
                .trim()
        })
        .filter(|l| !l.is_empty())
        .collect::<Vec<_>>()
        .join(" ")
}

fn collapse_truncate(s: &str, max_chars: usize) -> String {
    let mut out = String::new();
    let mut count = 0usize;
    let mut last_was_ws = true;
    for ch in s.chars() {
        if ch.is_whitespace() {
            if !last_was_ws && count < max_chars {
                out.push(' ');
                count += 1;
            }
            last_was_ws = true;
        } else {
            if count >= max_chars {
                out.push_str("...");
                return out;
            }
            out.push(ch);
            count += 1;
            last_was_ws = false;
        }
    }
    while out.ends_with(' ') {
        out.pop();
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::db::Database;
    use crate::query;
    use crate::scanner;

    #[test]
    fn extracts_classes_namespaces_templates_methods_calls_and_includes() {
        let src = r#"
#include <vector>
#include "math.hpp"

#define MAX_ITER 64
#define CLAMP(x, lo, hi) ((x) < (lo) ? (lo) : ((x) > (hi) ? (hi) : (x)))

using Scalar = float;
typedef unsigned int u32;

namespace engine::math {

/// 3D vector type.
struct Vec3 {
    Scalar x, y, z;
    Scalar length() const;
    Vec3 normalized() const {
        return scale(this->length());
    }
};

enum class Mode {
    Fast,
    Accurate,
};

template <typename T>
T clamp_val(T v) {
    return helper(v);
}

class Solver {
public:
    Solver() : count_(make_seed()) {}
    ~Solver();

    void step() {
        auto v = std::move(count_);
        printf("%d\n", v);
        this->helper();
        Vec3::dot(a, b);
        outer(inner());
    }

    void helper();
};

Vec3 Vec3::normalize() {
    return make_vec(1.0f);
}

} // namespace engine::math
"#;

        let ex = CppExtractor.extract(src).unwrap();
        let has_sym = |kind: SymbolKind, qname: &str| {
            ex.symbols
                .iter()
                .any(|s| s.kind == kind && s.qualified_name == qname)
        };
        let has_edge = |kind: EdgeKind, dst: &str| {
            ex.edges
                .iter()
                .any(|e| e.kind == kind && e.dst_name == dst)
        };

        assert!(has_sym(SymbolKind::Const, "MAX_ITER"));
        assert!(has_sym(SymbolKind::Macro, "CLAMP"));
        assert!(has_sym(SymbolKind::TypeAlias, "Scalar"));
        assert!(has_sym(SymbolKind::TypeAlias, "u32"));
        assert!(has_sym(SymbolKind::Module, "engine::math"));
        assert!(has_sym(SymbolKind::Struct, "engine::math::Vec3"));
        assert!(has_sym(SymbolKind::Enum, "engine::math::Mode"));
        assert!(has_sym(SymbolKind::Function, "engine::math::clamp_val"));
        assert!(has_sym(SymbolKind::Class, "engine::math::Solver"));
        assert!(has_sym(SymbolKind::Method, "engine::math::Vec3::length"));
        assert!(has_sym(SymbolKind::Method, "engine::math::Vec3::normalized"));
        assert!(has_sym(SymbolKind::Method, "engine::math::Vec3::normalize"));
        assert!(has_sym(SymbolKind::Method, "engine::math::Solver::Solver"));
        assert!(has_sym(SymbolKind::Method, "engine::math::Solver::~Solver"));
        assert!(has_sym(SymbolKind::Method, "engine::math::Solver::step"));
        assert!(has_sym(SymbolKind::Method, "engine::math::Solver::helper"));

        let vec3 = ex
            .symbols
            .iter()
            .find(|s| s.qualified_name == "engine::math::Vec3")
            .unwrap();
        assert!(vec3.doc.contains("3D vector type."));

        assert!(has_edge(EdgeKind::IncludesFile, "math.hpp"));
        assert!(has_edge(EdgeKind::Imports, "vector"));
        assert!(has_edge(EdgeKind::Calls, "make_seed"));
        assert!(has_edge(EdgeKind::Calls, "engine::math::Solver::helper"));
        assert!(has_edge(EdgeKind::Calls, "Vec3::dot"));
        assert!(has_edge(EdgeKind::Calls, "outer"));
        assert!(has_edge(EdgeKind::Calls, "inner"));
        assert!(has_edge(EdgeKind::Calls, "engine::math::Vec3::length"));
        assert!(has_edge(EdgeKind::Calls, "make_vec"));
        assert!(!has_edge(EdgeKind::Calls, "std::move"));
        assert!(!has_edge(EdgeKind::Calls, "printf"));
    }

    #[test]
    fn handles_utf8_comments_and_truncation_safely() {
        let src = format!(
            "// Commentaire étoilé avec accents éàü\nvoid greet_{}() {{}}\n",
            "é".repeat(220)
        );
        let ex = CppExtractor.extract(&src).unwrap();
        assert_eq!(ex.symbols.len(), 1);
        assert!(ex.symbols[0].doc.contains("étoilé"));
        assert!(ex.symbols[0].signature.ends_with("..."));
    }

    #[test]
    fn handles_deeply_nested_parens_without_stack_overflow() {
        let open = "(".repeat(8_000);
        let close = ")".repeat(8_000);
        let src = format!("int deep() {{ return {open}1{close}; }}\n");
        let ex = CppExtractor.extract(&src).unwrap();
        assert!(ex.symbols.iter().any(|s| s.name == "deep"));
    }

    #[test]
    fn preserves_calls_in_long_else_if_chain() {
        let mut src = String::from("void chain(int x) {\n    if (x == 0) { first(); }\n");
        for i in 1..2_000 {
            src.push_str(&format!("    else if (x == {i}) {{ mid(); }}\n"));
        }
        src.push_str("    else { final_call(); }\n}\n");
        let ex = CppExtractor.extract(&src).unwrap();
        assert!(ex.edges.iter().any(|e| e.dst_name == "final_call"));
        assert!(
            ex.edges.len() >= 2_001,
            "expected >= 2001 edges in 2000-branch else-if chain, got {}",
            ex.edges.len()
        );
    }

    #[test]
    fn long_namespaces_with_wide_array_does_not_explode_memory() {
        let ns_open = (0..10)
            .map(|i| format!("namespace ns{i}_{} {{ ", "N".repeat(2_000)))
            .collect::<Vec<_>>()
            .join("");
        let ns_close = "}".repeat(10);
        let arr = (0..15_000).map(|_| "0").collect::<Vec<_>>().join(",");
        let src = format!("{ns_open} int data[] = {{{arr}}}; {ns_close}\n");
        let t0 = std::time::Instant::now();
        let ex = CppExtractor.extract(&src).unwrap();
        assert!(t0.elapsed().as_millis() < 1500, "took too long: {:?}", t0.elapsed());
        for sym in &ex.symbols {
            assert!(sym.name.chars().count() <= crate::extract::MAX_NAME_CHARS);
            assert!(sym.qualified_name.chars().count() <= crate::extract::MAX_NAME_CHARS);
        }
    }

    #[test]
    fn function_pointers_are_not_functions() {
        let src = "struct A {
  int (*callback)(int); void (A::*method)(int);
  int (named)(int); int (*maker(int))(int); int (&list())[3]; int *plain(); int &ref();
};
int (*global)(int) = nullptr;
void (A::*other)(int) = nullptr;
int (*get(int x))(int) { return global; }
";
        let ext = CppExtractor.extract(src).unwrap();
        let names: Vec<_> = ext.symbols.iter().map(|s| s.name.as_str()).collect();
        assert_eq!(names, ["A", "named", "maker", "list", "plain", "ref", "get"]);
    }

    #[test]
    fn indexes_conversion_operators_and_deeply_qualified_names() {
        let src = "struct A { explicit operator bool() const { return at(); } bool at() const; };
A::operator const  char*() const { return at() ? \"\" : 0; }
const a::b::Motion& a::b::Motion::same() const { return *this; }
a::Pool<int>::Handle a::Pool<int>::take(int i) { return at(i); }
";
        let ext = CppExtractor.extract(src).unwrap();
        let names: Vec<_> = ext
            .symbols
            .iter()
            .map(|s| s.qualified_name.as_str())
            .collect();
        assert_eq!(
            names,
            [
                "A",
                "A::operator bool",
                "A::at",
                "A::operator const char*",
                "a::b::Motion::same",
                "a::Pool::take"
            ]
        );
        let calls: Vec<_> = ext
            .edges
            .iter()
            .map(|e| (e.src_symbol_index, e.dst_name.as_str()))
            .collect();
        assert_eq!(calls, [(Some(1), "at"), (Some(3), "at"), (Some(5), "at")]);
    }

    #[test]
    fn preserves_cpp_operator_names() {
        let src = r#"
template <typename T>
struct Box {
    bool operator<(const Box& o) const;
    bool operator<=(const Box& o) const;
    Box operator<<(int n) const;
    T* operator->() const;
};
"#;
        let ex = CppExtractor.extract(src).unwrap();
        let names: Vec<&str> = ex.symbols.iter().map(|s| s.qualified_name.as_str()).collect();
        for expected in [
            "Box::operator<",
            "Box::operator<=",
            "Box::operator<<",
            "Box::operator->",
        ] {
            assert!(names.contains(&expected), "missing {expected} in {names:?}");
        }
    }

    #[test]
    fn header_prototype_and_cpp_definition_resolve_exact_with_namespaces() {
        let dir = std::env::temp_dir().join(format!("cairn-cpp-proto-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("include")).unwrap();
        std::fs::create_dir_all(dir.join("src")).unwrap();

        std::fs::write(
            dir.join("include/solver.hpp"),
            r#"
namespace engine {
struct Vec {
    static float dot();
};
class Solver {
public:
    void step();
    void helper();
};
}
"#,
        )
        .unwrap();
        std::fs::write(
            dir.join("src/solver.cpp"),
            r#"
#include "solver.hpp"
namespace engine {
float Vec::dot() { return 1.0f; }
void Solver::step() {
    this->helper();
    Vec::dot();
}
void Solver::helper() {}
}
"#,
        )
        .unwrap();
        std::fs::write(
            dir.join("src/main.cpp"),
            r#"
#include "solver.hpp"
int main() {
    engine::Solver s;
    engine::Solver::step();
    return 0;
}
"#,
        )
        .unwrap();

        let mut db = Database::open_in_memory().unwrap();
        scanner::scan_repo(&dir, &mut db, true).unwrap();

        // `resolve_target` on ambiguous proto+def resolves unambiguously to the .cpp definition.
        let step_def = query::resolve_target(&db, "engine::Solver::step").unwrap();
        assert_eq!(step_def.file_path, "src/solver.cpp");
        assert!(!step_def.is_declaration);

        // Specifying the header file still reaches the prototype.
        let step_decl = query::resolve_target(&db, "solver.hpp:engine::Solver::step").unwrap();
        assert_eq!(step_decl.file_path, "include/solver.hpp");
        assert!(step_decl.is_declaration);

        // `this->helper()` inside namespace engine resolves Exact to src/solver.cpp.
        let helper_def = query::resolve_target(&db, "engine::Solver::helper").unwrap();
        let helper_in = db.incoming_edges_for_symbol(&helper_def).unwrap();
        assert!(
            helper_in.iter().any(|e| e.src_file_path == "src/solver.cpp"
                && e.confidence == crate::model::Confidence::Exact),
            "expected Exact call from src/solver.cpp: {helper_in:?}"
        );

        // `Vec::dot()` inside namespace engine resolves Exact to engine::Vec::dot in src/solver.cpp.
        let dot_def = query::resolve_target(&db, "engine::Vec::dot").unwrap();
        let dot_in = db.incoming_edges_for_symbol(&dot_def).unwrap();
        assert!(
            dot_in.iter().any(|e| e.src_file_path == "src/solver.cpp"
                && e.confidence == crate::model::Confidence::Exact),
            "expected Exact namespace-suffix call for Vec::dot: {dot_in:?}"
        );

        // Hotspots exclude .hpp prototypes (check the symbol ranking section before `Largest files:`).
        let hs = query::cmd_hotspots(&db, Some(Language::Cpp), crate::model::HotspotSort::Score, 10).unwrap();
        let sym_section = hs.split("Largest files:").next().unwrap();
        assert!(!sym_section.contains("include/solver.hpp"), "prototypes must not appear in hotspots: {sym_section}");
        assert!(sym_section.contains("src/solver.cpp"), "{sym_section}");

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn cross_file_cpp_include_and_call_resolution() {
        let dir = std::env::temp_dir().join(format!("cairn-cpp-xfile-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("include")).unwrap();
        std::fs::create_dir_all(dir.join("src")).unwrap();

        std::fs::write(
            dir.join("include/math.hpp"),
            "int compute_energy(int x) {\n    return x * 2;\n}\n",
        )
        .unwrap();
        std::fs::write(
            dir.join("src/main.cpp"),
            "#include \"../include/math.hpp\"\n\nint main() {\n    return compute_energy(21);\n}\n",
        )
        .unwrap();

        let mut db = Database::open_in_memory().unwrap();
        scanner::scan_repo(&dir, &mut db, true).unwrap();

        let callers = query::cmd_callers(&db, "math.hpp:compute_energy", 1, 10).unwrap();
        assert!(callers.contains("src/main.cpp"), "missing caller: {callers}");
        assert!(callers.contains("Included by:"), "missing include link: {callers}");

        let explore = query::cmd_explore(&db, &dir, "compute_energy", Some(Language::Cpp), 3, 60).unwrap();
        assert!(explore.contains("int compute_energy"), "{explore}");
        assert!(explore.contains("Included by (1):"), "{explore}");
        assert!(explore.contains("src/main.cpp"), "{explore}");

        let _ = std::fs::remove_dir_all(&dir);
    }
}
