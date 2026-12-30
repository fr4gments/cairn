use std::collections::HashSet;
use std::rc::Rc;

use anyhow::{Context, Result};
use tree_sitter::{Node, Parser};

use crate::extract::js_scope::JsScopes;
use crate::extract::{EdgeKey, LanguageExtractor, parse_with_timeout, truncate_name};
use crate::model::{EdgeKind, ExtractedEdge, ExtractedFile, ExtractedSymbol, Language, SymbolKind};

pub struct JavaScriptExtractor;

impl LanguageExtractor for JavaScriptExtractor {
    fn language(&self) -> Language {
        Language::JavaScript
    }

    fn extract(&self, source: &str) -> Result<ExtractedFile> {
        extract_with_grammar(
            tree_sitter_javascript::LANGUAGE.into(),
            "JavaScript",
            source,
        )
    }
}

pub struct TypeScriptExtractor;

impl LanguageExtractor for TypeScriptExtractor {
    fn language(&self) -> Language {
        Language::TypeScript
    }

    fn extract(&self, source: &str) -> Result<ExtractedFile> {
        extract_with_grammar(
            tree_sitter_typescript::LANGUAGE_TYPESCRIPT.into(),
            "TypeScript",
            source,
        )
    }
}

pub struct TsxExtractor;

impl LanguageExtractor for TsxExtractor {
    fn language(&self) -> Language {
        Language::TypeScript
    }

    fn extract(&self, source: &str) -> Result<ExtractedFile> {
        extract_with_grammar(
            tree_sitter_typescript::LANGUAGE_TSX.into(),
            "TSX",
            source,
        )
    }
}

fn extract_with_grammar(
    ts_lang: tree_sitter::Language,
    lang_label: &str,
    source: &str,
) -> Result<ExtractedFile> {
    let mut parser = Parser::new();
    parser
        .set_language(&ts_lang)
        .with_context(|| format!("failed to load {lang_label} tree-sitter grammar"))?;

    let tree = parse_with_timeout(&mut parser, source, lang_label)?;

    let mut collector = JsCollector {
        source,
        file: ExtractedFile::default(),
        seen_edges: HashSet::new(),
        scopes: JsScopes::collect(tree.root_node(), source),
        follows_types: lang_label == "JavaScript",
    };
    collector.walk_iterative(tree.root_node());
    collector.file.types = collector.scopes.describe_types();
    Ok(collector.file)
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
    is_exported: bool,
    in_ambient: bool,
    depth: usize,
    leading_doc: String,
}

struct JsCollector<'a, 'tree> {
    source: &'a str,
    file: ExtractedFile,
    seen_edges: HashSet<EdgeKey>,
    scopes: JsScopes<'tree, 'a>,
    /// The calls of TypeScript files are still linked by name.
    follows_types: bool,
}

impl<'a, 'tree> JsCollector<'a, 'tree> {
    /// Iterative AST traversal backed by an explicit heap stack with a strict depth cap,
    /// `Rc<str>` scopes, flattened `else if` / `binary_expression` chains, and O(1)
    /// slice-based comment lookup (avoiding O(depth) `prev_sibling()` calls).
    fn walk_iterative(&mut self, root: Node<'tree>) {
        let mut stack = vec![WalkFrame {
            node: root,
            parent_symbol_index: None,
            scope_prefix: None,
            current_class: None,
            in_class_body: false,
            enclosing_callable_index: None,
            outer_span_node: None,
            is_exported: false,
            in_ambient: false,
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
                is_exported,
                in_ambient,
                depth,
                leading_doc,
            } = frame;

            if depth > MAX_AST_DEPTH {
                continue;
            }

            match node.kind() {
                "if_statement" => {
                    // Flatten `else if` chains iteratively at the same depth so 2,000+
                    // chained branches don't hit MAX_AST_DEPTH.
                    if depth < MAX_AST_DEPTH {
                        let mut cur = node;
                        let mut parts: Vec<Node<'tree>> = Vec::new();
                        loop {
                            if let Some(cond) = cur.child_by_field_name("condition") {
                                parts.push(cond);
                            }
                            if let Some(cons) = cur.child_by_field_name("consequence") {
                                parts.push(cons);
                            }
                            let Some(alt) = cur.child_by_field_name("alternative") else {
                                break;
                            };
                            let next_if = if alt.kind() == "else_clause" {
                                alt.named_child(0).filter(|n| n.kind() == "if_statement")
                            } else if alt.kind() == "if_statement" {
                                Some(alt)
                            } else {
                                None
                            };
                            if let Some(nif) = next_if {
                                cur = nif;
                            } else {
                                parts.push(alt);
                                break;
                            }
                        }
                        for part in parts.into_iter().rev() {
                            stack.push(WalkFrame {
                                node: part,
                                parent_symbol_index,
                                scope_prefix: scope_prefix.clone(),
                                current_class: current_class.clone(),
                                in_class_body,
                                enclosing_callable_index,
                                outer_span_node: None,
                                is_exported: false,
                                in_ambient,
                                depth: depth + 1,
                                leading_doc: String::new(),
                            });
                        }
                    }
                    continue;
                }
                "binary_expression" => {
                    // Flatten left-recursive binary expression chains (`a + b + c + ...`)
                    // at the same depth so huge chains don't hit MAX_AST_DEPTH.
                    if depth < MAX_AST_DEPTH {
                        let mut cur = node;
                        let mut operands: Vec<Node<'tree>> = Vec::new();
                        while cur.kind() == "binary_expression" {
                            if let Some(right) = cur.child_by_field_name("right") {
                                operands.push(right);
                            }
                            let Some(left) = cur.child_by_field_name("left") else {
                                break;
                            };
                            if left.kind() == "binary_expression" {
                                cur = left;
                            } else {
                                operands.push(left);
                                break;
                            }
                        }
                        for op in operands {
                            stack.push(WalkFrame {
                                node: op,
                                parent_symbol_index,
                                scope_prefix: scope_prefix.clone(),
                                current_class: current_class.clone(),
                                in_class_body,
                                enclosing_callable_index,
                                outer_span_node: None,
                                is_exported: false,
                                in_ambient,
                                depth: depth + 1,
                                leading_doc: String::new(),
                            });
                        }
                    }
                    continue;
                }
                "export_statement" => {
                    if let Some(src_node) = node.child_by_field_name("source")
                        && let Some(spec) = extract_string_literal(src_node, self.source)
                    {
                        let line = node.start_position().row as u32 + 1;
                        let src = enclosing_callable_index.or(parent_symbol_index);
                        let (kind, target) = classify_module_specifier(&spec);
                        self.push_edge(src, target, kind, line, None);
                    }

                    if depth < MAX_AST_DEPTH {
                        let span_node = outer_span_node.unwrap_or(node);
                        let source_id = node.child_by_field_name("source").map(|n| n.id());
                        let mut cursor = node.walk();
                        let children: Vec<Node<'tree>> = node.named_children(&mut cursor).collect();
                        for child in children.into_iter().rev() {
                            if Some(child.id()) == source_id {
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
                                is_exported: true,
                                in_ambient,
                                depth: depth + 1,
                                leading_doc: leading_doc.clone(),
                            });
                        }
                    }
                    continue;
                }
                "ambient_declaration" => {
                    if depth < MAX_AST_DEPTH {
                        let span_node = outer_span_node.unwrap_or(node);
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
                                outer_span_node: Some(span_node),
                                is_exported,
                                in_ambient: true,
                                depth: depth + 1,
                                leading_doc: leading_doc.clone(),
                            });
                        }
                    }
                    continue;
                }
                "internal_module" | "module" => {
                    let mod_name = node
                        .child_by_field_name("name")
                        .and_then(|n| extract_symbol_name(n, self.source))
                        .filter(|s| !s.is_empty());
                    let (new_parent, new_scope) = if let Some(name) = mod_name {
                        let span_node = outer_span_node.unwrap_or(node);
                        let qualified = truncate_name(&join_scope(scope_prefix.as_deref(), &name));
                        let signature = extract_signature_before_body(
                            span_node,
                            node.child_by_field_name("body"),
                            self.source,
                        );
                        let idx = self.push_symbol(
                            span_node,
                            parent_symbol_index,
                            SymbolKind::Module,
                            name,
                            qualified.clone(),
                            signature,
                            leading_doc,
                            in_ambient,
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
                            in_ambient,
                            depth + 1,
                        );
                    }
                    continue;
                }
                "class_declaration" | "abstract_class_declaration" => {
                    let Some(name_node) = node.child_by_field_name("name") else {
                        continue;
                    };
                    let Some(name) = self.node_text(name_node).map(|s| s.trim().to_string()) else {
                        continue;
                    };
                    if name.is_empty() {
                        continue;
                    }
                    let span_node = outer_span_node.unwrap_or(node);
                    let qualified = truncate_name(&join_scope(scope_prefix.as_deref(), &name));
                    let signature = extract_signature_before_body(
                        span_node,
                        node.child_by_field_name("body"),
                        self.source,
                    );
                    let idx = self.push_symbol(
                        span_node,
                        parent_symbol_index,
                        SymbolKind::Class,
                        name,
                        qualified.clone(),
                        signature,
                        leading_doc,
                        in_ambient,
                    );
                    if depth < MAX_AST_DEPTH
                        && let Some(body) = node.child_by_field_name("body")
                    {
                        let q_rc: Rc<str> = Rc::from(qualified);
                        self.push_children_with_docs(
                            &mut stack,
                            body,
                            Some(idx),
                            Some(Rc::clone(&q_rc)),
                            Some(q_rc),
                            true,
                            None,
                            in_ambient,
                            depth + 1,
                        );
                    }
                    continue;
                }
                "interface_declaration" => {
                    let Some(name_node) = node.child_by_field_name("name") else {
                        continue;
                    };
                    let Some(name) = self.node_text(name_node).map(|s| s.trim().to_string()) else {
                        continue;
                    };
                    if name.is_empty() {
                        continue;
                    }
                    let span_node = outer_span_node.unwrap_or(node);
                    let qualified = truncate_name(&join_scope(scope_prefix.as_deref(), &name));
                    let signature = extract_signature_before_body(
                        span_node,
                        node.child_by_field_name("body"),
                        self.source,
                    );
                    let idx = self.push_symbol(
                        span_node,
                        parent_symbol_index,
                        SymbolKind::Interface,
                        name,
                        qualified.clone(),
                        signature,
                        leading_doc,
                        in_ambient,
                    );
                    if depth < MAX_AST_DEPTH
                        && let Some(body) = node.child_by_field_name("body")
                    {
                        let q_rc: Rc<str> = Rc::from(qualified);
                        self.push_children_with_docs(
                            &mut stack,
                            body,
                            Some(idx),
                            Some(Rc::clone(&q_rc)),
                            Some(q_rc),
                            true,
                            None,
                            in_ambient,
                            depth + 1,
                        );
                    }
                    continue;
                }
                "type_alias_declaration" => {
                    if let Some(name_node) = node.child_by_field_name("name")
                        && let Some(name) = self.node_text(name_node).map(|s| s.trim().to_string())
                        && !name.is_empty()
                    {
                        let span_node = outer_span_node.unwrap_or(node);
                        let qualified = join_scope(scope_prefix.as_deref(), &name);
                        let signature = collapse_truncate(
                            self.source
                                .get(span_node.start_byte()..span_node.end_byte())
                                .unwrap_or(""),
                            160,
                        );
                        self.push_symbol(
                            span_node,
                            parent_symbol_index,
                            SymbolKind::TypeAlias,
                            name,
                            qualified,
                            signature,
                            leading_doc,
                            in_ambient,
                        );
                    }
                    continue;
                }
                "enum_declaration" => {
                    if let Some(name_node) = node.child_by_field_name("name")
                        && let Some(name) = self.node_text(name_node).map(|s| s.trim().to_string())
                        && !name.is_empty()
                    {
                        let span_node = outer_span_node.unwrap_or(node);
                        let qualified = join_scope(scope_prefix.as_deref(), &name);
                        let signature = extract_signature_before_body(
                            span_node,
                            node.child_by_field_name("body"),
                            self.source,
                        );
                        self.push_symbol(
                            span_node,
                            parent_symbol_index,
                            SymbolKind::Enum,
                            name,
                            qualified,
                            signature,
                            leading_doc,
                            in_ambient,
                        );
                    }
                    continue;
                }
                "function_declaration" | "generator_function_declaration" => {
                    if let Some(name_node) = node.child_by_field_name("name")
                        && let Some(name) = self.node_text(name_node).map(|s| s.trim().to_string())
                        && !name.is_empty()
                    {
                        let span_node = outer_span_node.unwrap_or(node);
                        let qualified = join_scope(scope_prefix.as_deref(), &name);
                        let signature = extract_signature_before_body(
                            span_node,
                            node.child_by_field_name("body"),
                            self.source,
                        );
                        let idx = self.push_symbol(
                            span_node,
                            parent_symbol_index,
                            SymbolKind::Function,
                            name,
                            qualified,
                            signature,
                            leading_doc,
                            in_ambient,
                        );
                        if depth < MAX_AST_DEPTH
                            && let Some(body) = node.child_by_field_name("body")
                        {
                            self.push_function(
                                &mut stack,
                                node,
                                body,
                                Some(idx),
                                scope_prefix,
                                current_class,
                                Some(idx),
                                in_ambient,
                                depth + 1,
                            );
                        }
                        continue;
                    }
                }
                "function_signature" => {
                    if let Some(name_node) = node.child_by_field_name("name")
                        && let Some(name) = self.node_text(name_node).map(|s| s.trim().to_string())
                        && !name.is_empty()
                    {
                        let span_node = outer_span_node.unwrap_or(node);
                        let qualified = join_scope(scope_prefix.as_deref(), &name);
                        let signature = extract_signature_before_body(span_node, None, self.source);
                        self.push_symbol(
                            span_node,
                            parent_symbol_index,
                            SymbolKind::Function,
                            name,
                            qualified,
                            signature,
                            leading_doc,
                            true,
                        );
                    }
                    continue;
                }
                "method_definition" => {
                    if in_class_body && enclosing_callable_index.is_none() {
                        if let Some(name_node) = node.child_by_field_name("name")
                            && let Some(name) = extract_symbol_name(name_node, self.source)
                            && !name.is_empty()
                        {
                            let owner = current_class
                                .as_deref()
                                .or(scope_prefix.as_deref())
                                .unwrap_or("");
                            let qualified = if owner.is_empty() {
                                name.clone()
                            } else {
                                format!("{owner}::{name}")
                            };
                            let signature = extract_signature_before_body(
                                node,
                                node.child_by_field_name("body"),
                                self.source,
                            );
                            let idx = self.push_symbol(
                                node,
                                parent_symbol_index,
                                SymbolKind::Method,
                                name,
                                qualified,
                                signature,
                                leading_doc,
                                in_ambient,
                            );
                            if depth < MAX_AST_DEPTH
                                && let Some(body) = node.child_by_field_name("body")
                            {
                                self.push_function(
                                    &mut stack,
                                    node,
                                    body,
                                    Some(idx),
                                    scope_prefix,
                                    current_class,
                                    Some(idx),
                                    in_ambient,
                                    depth + 1,
                                );
                            }
                            continue;
                        }
                    } else if depth < MAX_AST_DEPTH
                        && let Some(body) = node.child_by_field_name("body")
                    {
                        self.push_function(
                            &mut stack,
                            node,
                            body,
                            parent_symbol_index,
                            scope_prefix,
                            current_class,
                            enclosing_callable_index,
                            in_ambient,
                            depth + 1,
                        );
                        continue;
                    }
                }
                "abstract_method_signature" | "method_signature" => {
                    if in_class_body
                        && enclosing_callable_index.is_none()
                        && let Some(name_node) = node.child_by_field_name("name")
                        && let Some(name) = extract_symbol_name(name_node, self.source)
                        && !name.is_empty()
                    {
                        let owner = current_class
                            .as_deref()
                            .or(scope_prefix.as_deref())
                            .unwrap_or("");
                        let qualified = if owner.is_empty() {
                            name.clone()
                        } else {
                            format!("{owner}::{name}")
                        };
                        let signature = extract_signature_before_body(node, None, self.source);
                        self.push_symbol(
                            node,
                            parent_symbol_index,
                            SymbolKind::Method,
                            name,
                            qualified,
                            signature,
                            leading_doc,
                            true,
                        );
                    }
                    continue;
                }
                "public_field_definition" | "field_definition" => {
                    if in_class_body && enclosing_callable_index.is_none() {
                        if let Some(val_node) = node.child_by_field_name("value") {
                            let unwrapped = unwrap_expr(val_node);
                            if is_callable_expr(unwrapped)
                                && let Some(name_node) = node
                                    .child_by_field_name("name")
                                    .or_else(|| node.child_by_field_name("property"))
                                && let Some(name) = extract_symbol_name(name_node, self.source)
                                && !name.is_empty()
                            {
                                let owner = current_class
                                    .as_deref()
                                    .or(scope_prefix.as_deref())
                                    .unwrap_or("");
                                let qualified = if owner.is_empty() {
                                    name.clone()
                                } else {
                                    format!("{owner}::{name}")
                                };
                                let signature = extract_signature_before_body(
                                    node,
                                    unwrapped.child_by_field_name("body"),
                                    self.source,
                                );
                                let idx = self.push_symbol(
                                    node,
                                    parent_symbol_index,
                                    SymbolKind::Method,
                                    name,
                                    qualified,
                                    signature,
                                    leading_doc,
                                    in_ambient,
                                );
                                if depth < MAX_AST_DEPTH
                                    && let Some(body) = unwrapped.child_by_field_name("body")
                                {
                                    self.push_function(
                                        &mut stack,
                                        unwrapped,
                                        body,
                                        Some(idx),
                                        scope_prefix,
                                        current_class,
                                        Some(idx),
                                        in_ambient,
                                        depth + 1,
                                    );
                                }
                                continue;
                            }
                            if depth < MAX_AST_DEPTH {
                                stack.push(WalkFrame {
                                    node: val_node,
                                    parent_symbol_index,
                                    scope_prefix,
                                    current_class,
                                    in_class_body: false,
                                    enclosing_callable_index,
                                    outer_span_node: None,
                                    is_exported: false,
                                    in_ambient,
                                    depth: depth + 1,
                                    leading_doc: String::new(),
                                });
                            }
                        }
                        continue;
                    }
                }
                "lexical_declaration" | "variable_declaration" => {
                    let is_const = node.kind() == "lexical_declaration"
                        && node
                            .child(0)
                            .is_some_and(|c| c.kind() == "const");
                    let mut cursor = node.walk();
                    let declarators: Vec<Node<'tree>> = node
                        .named_children(&mut cursor)
                        .filter(|c| c.kind() == "variable_declarator")
                        .collect();
                    let single_decl = declarators.len() == 1;

                    if enclosing_callable_index.is_none() {
                        for decl in declarators.into_iter().rev() {
                            let span_node = if single_decl {
                                outer_span_node.unwrap_or(node)
                            } else {
                                decl
                            };
                            let doc = if single_decl {
                                leading_doc.clone()
                            } else {
                                String::new()
                            };
                            let val_node = decl.child_by_field_name("value");
                            let name_opt = decl
                                .child_by_field_name("name")
                                .filter(|n| n.kind() == "identifier")
                                .and_then(|n| self.node_text(n))
                                .filter(|s| !s.is_empty());

                            if let Some(name) = name_opt {
                                if let Some(raw_val) = val_node {
                                    let unwrapped = unwrap_expr(raw_val);
                                    if is_callable_expr(unwrapped) {
                                        let qualified = join_scope(scope_prefix.as_deref(), &name);
                                        let signature = extract_signature_before_body(
                                            span_node,
                                            unwrapped.child_by_field_name("body"),
                                            self.source,
                                        );
                                        let idx = self.push_symbol(
                                            span_node,
                                            parent_symbol_index,
                                            SymbolKind::Function,
                                            name,
                                            qualified,
                                            signature,
                                            doc,
                                            in_ambient,
                                        );
                                        if depth < MAX_AST_DEPTH
                                            && let Some(body) = unwrapped.child_by_field_name("body")
                                        {
                                            self.push_function(
                                                &mut stack,
                                                unwrapped,
                                                body,
                                                Some(idx),
                                                scope_prefix.clone(),
                                                current_class.clone(),
                                                Some(idx),
                                                in_ambient,
                                                depth + 1,
                                            );
                                        }
                                        continue;
                                    } else if unwrapped.kind() == "class" {
                                        let qualified = truncate_name(&join_scope(
                                            scope_prefix.as_deref(),
                                            &name,
                                        ));
                                        let signature = extract_signature_before_body(
                                            span_node,
                                            unwrapped.child_by_field_name("body"),
                                            self.source,
                                        );
                                        let idx = self.push_symbol(
                                            span_node,
                                            parent_symbol_index,
                                            SymbolKind::Class,
                                            name,
                                            qualified.clone(),
                                            signature,
                                            doc,
                                            in_ambient,
                                        );
                                        if depth < MAX_AST_DEPTH
                                            && let Some(body) = unwrapped.child_by_field_name("body")
                                        {
                                            let q_rc: Rc<str> = Rc::from(qualified);
                                            self.push_children_with_docs(
                                                &mut stack,
                                                body,
                                                Some(idx),
                                                Some(Rc::clone(&q_rc)),
                                                Some(q_rc),
                                                true,
                                                None,
                                                in_ambient,
                                                depth + 1,
                                            );
                                        }
                                        continue;
                                    } else if (is_const && (is_constant_name(&name) || is_exported))
                                        || in_ambient
                                    {
                                        let qualified = join_scope(scope_prefix.as_deref(), &name);
                                        let signature = collapse_truncate(
                                            self.source
                                                .get(span_node.start_byte()..span_node.end_byte())
                                                .unwrap_or(""),
                                            160,
                                        );
                                        let idx = self.push_symbol(
                                            span_node,
                                            parent_symbol_index,
                                            SymbolKind::Const,
                                            name,
                                            qualified,
                                            signature,
                                            doc,
                                            in_ambient,
                                        );
                                        if depth < MAX_AST_DEPTH {
                                            stack.push(WalkFrame {
                                                node: raw_val,
                                                parent_symbol_index: Some(idx),
                                                scope_prefix: scope_prefix.clone(),
                                                current_class: current_class.clone(),
                                                in_class_body: false,
                                                enclosing_callable_index: Some(idx),
                                                outer_span_node: None,
                                                is_exported: false,
                                                in_ambient,
                                                depth: depth + 1,
                                                leading_doc: String::new(),
                                            });
                                        }
                                        continue;
                                    }
                                } else if in_ambient {
                                    let qualified = join_scope(scope_prefix.as_deref(), &name);
                                    let signature = collapse_truncate(
                                        self.source
                                            .get(span_node.start_byte()..span_node.end_byte())
                                            .unwrap_or(""),
                                        160,
                                    );
                                    self.push_symbol(
                                        span_node,
                                        parent_symbol_index,
                                        SymbolKind::Const,
                                        name,
                                        qualified,
                                        signature,
                                        doc,
                                        true,
                                    );
                                    continue;
                                }
                            }

                            if depth < MAX_AST_DEPTH
                                && let Some(raw_val) = val_node
                            {
                                stack.push(WalkFrame {
                                    node: raw_val,
                                    parent_symbol_index,
                                    scope_prefix: scope_prefix.clone(),
                                    current_class: current_class.clone(),
                                    in_class_body: false,
                                    enclosing_callable_index,
                                    outer_span_node: None,
                                    is_exported: false,
                                    in_ambient,
                                    depth: depth + 1,
                                    leading_doc: String::new(),
                                });
                            }
                        }
                    } else if depth < MAX_AST_DEPTH {
                        for decl in declarators.into_iter().rev() {
                            if let Some(raw_val) = decl.child_by_field_name("value") {
                                stack.push(WalkFrame {
                                    node: raw_val,
                                    parent_symbol_index,
                                    scope_prefix: scope_prefix.clone(),
                                    current_class: current_class.clone(),
                                    in_class_body: false,
                                    enclosing_callable_index,
                                    outer_span_node: None,
                                    is_exported: false,
                                    in_ambient,
                                    depth: depth + 1,
                                    leading_doc: String::new(),
                                });
                            }
                        }
                    }
                    continue;
                }
                "assignment_expression" if enclosing_callable_index.is_none() => {
                    if let Some(left) = node.child_by_field_name("left")
                        && let Some(right) = node.child_by_field_name("right")
                        && let Some(export_name) = extract_commonjs_export_name(left, self.source)
                    {
                        let unwrapped = unwrap_expr(right);
                        if is_callable_expr(unwrapped) {
                            let qualified = join_scope(scope_prefix.as_deref(), &export_name);
                            let signature = extract_signature_before_body(
                                node,
                                unwrapped.child_by_field_name("body"),
                                self.source,
                            );
                            let idx = self.push_symbol(
                                node,
                                parent_symbol_index,
                                SymbolKind::Function,
                                export_name,
                                qualified,
                                signature,
                                leading_doc,
                                in_ambient,
                            );
                            if depth < MAX_AST_DEPTH
                                && let Some(body) = unwrapped.child_by_field_name("body")
                            {
                                self.push_function(
                                    &mut stack,
                                    unwrapped,
                                    body,
                                    Some(idx),
                                    scope_prefix,
                                    current_class,
                                    Some(idx),
                                    in_ambient,
                                    depth + 1,
                                );
                            }
                            continue;
                        }
                    }
                }
                "import_statement" => {
                    let source_node = node.child_by_field_name("source").or_else(|| {
                        let mut cursor = node.walk();
                        node.named_children(&mut cursor)
                            .find(|c| c.kind() == "import_require_clause")
                            .and_then(|clause| {
                                clause.child_by_field_name("source").or_else(|| {
                                    let mut c_cur = clause.walk();
                                    clause
                                        .named_children(&mut c_cur)
                                        .find(|n| n.kind() == "string")
                                })
                            })
                    });
                    if let Some(src_node) = source_node
                        && let Some(spec) = extract_string_literal(src_node, self.source)
                    {
                        let line = node.start_position().row as u32 + 1;
                        let src = enclosing_callable_index.or(parent_symbol_index);
                        let (kind, target) = classify_module_specifier(&spec);
                        self.push_edge(src, target, kind, line, None);
                    }
                    continue;
                }
                "call_expression" => {
                    if let Some(func_node) = node.child_by_field_name("function") {
                        let line = node.start_position().row as u32 + 1;
                        let src = enclosing_callable_index.or(parent_symbol_index);

                        let is_require_or_import = func_node.kind() == "import"
                            || (func_node.kind() == "identifier"
                                && self.node_text(func_node).as_deref() == Some("require"));

                        if is_require_or_import {
                            if let Some(args) = node.child_by_field_name("arguments")
                                && let Some(first_arg) = args.named_child(0)
                                && let Some(spec) = extract_string_literal(first_arg, self.source)
                            {
                                let (kind, target) = classify_module_specifier(&spec);
                                self.push_edge(src, target, kind, line, None);
                            }
                        } else {
                            match func_node.kind() {
                                "identifier" => {
                                    if let Some(name) = self.node_text(func_node)
                                        && !is_noisy_call(&name)
                                    {
                                        let receiver = self.scopes.callee_receiver(func_node);
                                        self.push_edge(
                                            src,
                                            name,
                                            EdgeKind::Calls,
                                            line,
                                            Some(receiver),
                                        );
                                    }
                                }
                                "member_expression" => {
                                    self.emit_member_call(
                                        func_node,
                                        src,
                                        current_class.as_deref(),
                                        line,
                                    );
                                }
                                _ => {}
                            }
                        }
                    }
                }
                "new_expression" => {
                    if let Some(ctor) = node.child_by_field_name("constructor") {
                        let line = node.start_position().row as u32 + 1;
                        let src = enclosing_callable_index.or(parent_symbol_index);
                        let ctor_name = match ctor.kind() {
                            "identifier" => self.node_text(ctor),
                            "member_expression" => ctor
                                .child_by_field_name("property")
                                .and_then(|p| self.node_text(p)),
                            _ => None,
                        };
                        if let Some(name) = ctor_name
                            && !name.is_empty()
                            && !is_noisy_constructor(&name)
                        {
                            let receiver = self.scopes.callee_receiver(ctor);
                            self.push_edge(src, name, EdgeKind::Calls, line, Some(receiver));
                        }
                    }
                }
                "jsx_opening_element" | "jsx_self_closing_element" => {
                    if let Some(name_node) = node.child_by_field_name("name") {
                        let line = node.start_position().row as u32 + 1;
                        let src = enclosing_callable_index.or(parent_symbol_index);
                        if let Some(comp) = extract_jsx_component_name(name_node, self.source) {
                            let receiver = self.scopes.callee_receiver(name_node);
                            self.push_edge(src, comp, EdgeKind::Calls, line, Some(receiver));
                        }
                    }
                }
                _ => {}
            }

            if depth >= MAX_AST_DEPTH {
                continue;
            }
            self.push_children_with_docs(
                &mut stack,
                node,
                parent_symbol_index,
                scope_prefix,
                current_class,
                in_class_body,
                enclosing_callable_index,
                in_ambient,
                depth + 1,
            );
        }
    }

    fn emit_member_call(
        &mut self,
        member: Node<'tree>,
        src: Option<usize>,
        current_class: Option<&str>,
        line: u32,
    ) {
        let Some(prop_node) = member.child_by_field_name("property") else {
            return;
        };
        let Some(prop_name) = self.node_text(prop_node) else {
            return;
        };
        if prop_name.is_empty() {
            return;
        }
        let receiver = self.scopes.callee_receiver(member);
        let obj_node = member.child_by_field_name("object");
        if let Some(obj) = obj_node {
            if obj.kind() == "this"
                && let Some(cls) = current_class
            {
                let dst = format!("{cls}::{prop_name}");
                self.push_edge(src, dst, EdgeKind::Calls, line, Some(receiver));
                return;
            }
            if obj.kind() == "identifier"
                && let Some(obj_name) = self.node_text(obj)
                && is_noisy_global(&obj_name)
            {
                return;
            }
        }
        if !is_noisy_method(&prop_name) {
            self.push_edge(src, prop_name, EdgeKind::Calls, line, Some(receiver));
        }
    }

    /// Pushes what a function does: its body, `helper()` for `() => helper()`, and the default
    /// values of its parameters.
    #[allow(clippy::too_many_arguments)]
    fn push_function(
        &self,
        stack: &mut Vec<WalkFrame<'tree>>,
        function: Node<'tree>,
        body: Node<'tree>,
        parent_symbol_index: Option<usize>,
        scope_prefix: Option<Rc<str>>,
        current_class: Option<Rc<str>>,
        enclosing_callable_index: Option<usize>,
        in_ambient: bool,
        depth: usize,
    ) {
        let is_block = body.kind() == "statement_block";
        let parts = [Some(body).filter(|_| !is_block), function.child_by_field_name("parameters")];
        if is_block {
            self.push_children_with_docs(
                stack,
                body,
                parent_symbol_index,
                scope_prefix.clone(),
                current_class.clone(),
                false,
                enclosing_callable_index,
                in_ambient,
                depth,
            );
        }
        for node in parts.into_iter().flatten() {
            stack.push(WalkFrame {
                node,
                parent_symbol_index,
                scope_prefix: scope_prefix.clone(),
                current_class: current_class.clone(),
                in_class_body: false,
                enclosing_callable_index,
                outer_span_node: None,
                is_exported: false,
                in_ambient,
                depth,
                leading_doc: String::new(),
            });
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn push_children_with_docs(
        &self,
        stack: &mut Vec<WalkFrame<'tree>>,
        parent: Node<'tree>,
        parent_symbol_index: Option<usize>,
        scope_prefix: Option<Rc<str>>,
        current_class: Option<Rc<str>>,
        in_class_body: bool,
        enclosing_callable_index: Option<usize>,
        in_ambient: bool,
        depth: usize,
    ) {
        let mut cursor = parent.walk();
        let children: Vec<Node<'tree>> = parent.children(&mut cursor).collect();
        for i in (0..children.len()).rev() {
            let child = children[i];
            if child.kind() == "comment" {
                continue;
            }
            let child_doc = if is_doc_target_kind(child.kind()) {
                extract_leading_comments_from_slice(&children, i, self.source)
            } else {
                String::new()
            };
            stack.push(WalkFrame {
                node: child,
                parent_symbol_index,
                scope_prefix: scope_prefix.clone(),
                current_class: current_class.clone(),
                in_class_body,
                enclosing_callable_index,
                outer_span_node: None,
                is_exported: false,
                in_ambient,
                depth,
                leading_doc: child_doc,
            });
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
        let start_line = node.start_position().row as u32 + 1;
        let end_line = node.end_position().row as u32 + 1;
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
            start_line,
            end_line,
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
        receiver: Option<String>,
    ) {
        let receiver = receiver.filter(|_| self.follows_types);
        let key = (src_symbol_index, kind, dst_name.clone(), line, receiver.clone());
        if self.seen_edges.insert(key) {
            self.file.edges.push(ExtractedEdge {
                src_symbol_index,
                dst_name,
                kind,
                line,
                receiver,
            });
        }
    }

    fn node_text(&self, node: Node) -> Option<String> {
        let slice = self.source.get(node.start_byte()..node.end_byte())?;
        Some(slice.to_string())
    }
}

fn is_doc_target_kind(kind: &str) -> bool {
    matches!(
        kind,
        "export_statement"
            | "ambient_declaration"
            | "internal_module"
            | "module"
            | "class_declaration"
            | "abstract_class_declaration"
            | "interface_declaration"
            | "type_alias_declaration"
            | "enum_declaration"
            | "function_declaration"
            | "generator_function_declaration"
            | "function_signature"
            | "method_definition"
            | "abstract_method_signature"
            | "method_signature"
            | "public_field_definition"
            | "field_definition"
            | "lexical_declaration"
            | "variable_declaration"
            | "assignment_expression"
    )
}

pub(super) fn is_callable_expr(node: Node) -> bool {
    matches!(
        node.kind(),
        "arrow_function" | "function_expression" | "function" | "generator_function"
    )
}

pub(super) fn unwrap_expr(mut node: Node) -> Node {
    loop {
        match node.kind() {
            "parenthesized_expression" => {
                if let Some(inner) = node.named_child(0) {
                    node = inner;
                } else {
                    break;
                }
            }
            "as_expression" | "satisfies_expression" | "non_null_expression" => {
                if let Some(inner) = node.named_child(0) {
                    node = inner;
                } else {
                    break;
                }
            }
            _ => break,
        }
    }
    node
}

fn extract_symbol_name(node: Node, source: &str) -> Option<String> {
    let raw = source.get(node.start_byte()..node.end_byte())?.trim();
    let unquoted = strip_quotes(raw);
    if unquoted.is_empty() {
        None
    } else {
        Some(unquoted.to_string())
    }
}

fn extract_string_literal(node: Node, source: &str) -> Option<String> {
    match node.kind() {
        "string" => {
            let raw = source.get(node.start_byte()..node.end_byte())?.trim();
            let s = strip_quotes(raw);
            if s.is_empty() {
                None
            } else {
                Some(s.to_string())
            }
        }
        "template_string" => {
            // Only extract static template literals with no `${...}` substitutions.
            let mut cursor = node.walk();
            if node
                .named_children(&mut cursor)
                .any(|c| c.kind() == "template_substitution")
            {
                return None;
            }
            let raw = source.get(node.start_byte()..node.end_byte())?.trim();
            let s = strip_quotes(raw);
            if s.is_empty() {
                None
            } else {
                Some(s.to_string())
            }
        }
        _ => None,
    }
}

pub(super) fn strip_quotes(s: &str) -> &str {
    if s.len() >= 2
        && ((s.starts_with('"') && s.ends_with('"'))
            || (s.starts_with('\'') && s.ends_with('\''))
            || (s.starts_with('`') && s.ends_with('`')))
    {
        &s[1..s.len() - 1]
    } else {
        s
    }
}

fn classify_module_specifier(spec: &str) -> (EdgeKind, String) {
    if spec == "." || spec == ".." || spec.starts_with("./") || spec.starts_with("../") {
        (EdgeKind::IncludesFile, spec.to_string())
    } else {
        (EdgeKind::Imports, collapse_truncate(spec, 120))
    }
}

fn extract_commonjs_export_name(left: Node, source: &str) -> Option<String> {
    if left.kind() != "member_expression" {
        return None;
    }
    let obj = left.child_by_field_name("object")?;
    let prop = left.child_by_field_name("property")?;
    let prop_name = source.get(prop.start_byte()..prop.end_byte())?.trim();
    if prop_name.is_empty() {
        return None;
    }

    if obj.kind() == "identifier"
        && source.get(obj.start_byte()..obj.end_byte())?.trim() == "exports"
    {
        return Some(prop_name.to_string());
    }
    if obj.kind() == "member_expression" {
        let base_obj = obj.child_by_field_name("object")?;
        let base_prop = obj.child_by_field_name("property")?;
        if base_obj.kind() == "identifier"
            && source
                .get(base_obj.start_byte()..base_obj.end_byte())?
                .trim()
                == "module"
            && source
                .get(base_prop.start_byte()..base_prop.end_byte())?
                .trim()
                == "exports"
        {
            return Some(prop_name.to_string());
        }
    }
    None
}

fn extract_jsx_component_name(name_node: Node, source: &str) -> Option<String> {
    match name_node.kind() {
        "identifier" => {
            let text = source.get(name_node.start_byte()..name_node.end_byte())?.trim();
            if text.starts_with(|c: char| c.is_ascii_uppercase()) {
                Some(text.to_string())
            } else {
                None
            }
        }
        "member_expression" => {
            let text = source.get(name_node.start_byte()..name_node.end_byte())?.trim();
            if !text.starts_with(|c: char| c.is_ascii_uppercase()) {
                return None;
            }
            let prop = name_node.child_by_field_name("property")?;
            let prop_text = source.get(prop.start_byte()..prop.end_byte())?.trim();
            if prop_text.is_empty() {
                None
            } else {
                Some(prop_text.to_string())
            }
        }
        "nested_identifier" => {
            let text = source.get(name_node.start_byte()..name_node.end_byte())?.trim();
            if !text.starts_with(|c: char| c.is_ascii_uppercase()) {
                return None;
            }
            let last = name_node.named_child(name_node.named_child_count().checked_sub(1)?)?;
            let prop_text = source.get(last.start_byte()..last.end_byte())?.trim();
            if prop_text.is_empty() {
                None
            } else {
                Some(prop_text.to_string())
            }
        }
        _ => None,
    }
}

fn join_scope(scope: Option<&str>, name: &str) -> String {
    match scope {
        Some(s) if !s.is_empty() => format!("{s}::{name}"),
        _ => name.to_string(),
    }
}

fn is_constant_name(name: &str) -> bool {
    let mut has_alpha = false;
    for ch in name.chars() {
        if ch.is_ascii_uppercase() {
            has_alpha = true;
        } else if !ch.is_ascii_digit() && ch != '_' {
            return false;
        }
    }
    has_alpha
}

fn extract_signature_before_body(
    span_node: Node,
    body_node: Option<Node>,
    source: &str,
) -> String {
    let start = span_node.start_byte();
    let end = match body_node {
        Some(body) if body.start_byte() >= start && body.start_byte() <= span_node.end_byte() => {
            body.start_byte()
        }
        _ => span_node.end_byte(),
    };
    let header = source.get(start..end).unwrap_or("").trim().trim_end_matches(';');
    collapse_truncate(header, 160)
}

fn extract_leading_comments_from_slice(siblings: &[Node], idx: usize, source: &str) -> String {
    if idx == 0 {
        return String::new();
    }
    let mut parts: Vec<String> = Vec::new();
    let mut expected_next_start_row = siblings[idx].start_position().row;
    let mut j = idx;
    while j > 0 {
        j -= 1;
        let sib = siblings[j];
        if sib.kind() != "comment" {
            break;
        }
        let end_row = sib.end_position().row;
        if expected_next_start_row > end_row + 1 {
            break;
        }
        if let Some(raw) = source.get(sib.start_byte()..sib.end_byte()) {
            let cleaned = clean_js_comment(raw);
            if !cleaned.is_empty() {
                parts.push(cleaned);
            }
        }
        expected_next_start_row = sib.start_position().row;
    }
    if parts.is_empty() {
        return String::new();
    }
    parts.reverse();
    collapse_truncate(&parts.join(" "), 200)
}

fn clean_js_comment(raw: &str) -> String {
    let trimmed = raw.trim();
    if let Some(rest) = trimmed.strip_prefix("//") {
        return rest.trim().to_string();
    }
    if let Some(inner) = trimmed
        .strip_prefix("/**")
        .or_else(|| trimmed.strip_prefix("/*"))
        .and_then(|s| s.strip_suffix("*/"))
    {
        let mut lines = Vec::new();
        for line in inner.lines() {
            let l = line.trim().trim_start_matches('*').trim();
            if !l.is_empty() && !l.starts_with('@') {
                lines.push(l);
            }
        }
        return lines.join(" ");
    }
    String::new()
}

fn collapse_truncate(s: &str, max_chars: usize) -> String {
    let mut out = String::new();
    let mut last_ws = true;
    let mut count = 0usize;
    for ch in s.chars() {
        if ch.is_whitespace() {
            if !last_ws {
                if count >= max_chars {
                    out.push('…');
                    return out;
                }
                out.push(' ');
                count += 1;
                last_ws = true;
            }
        } else {
            if count >= max_chars {
                out.push('…');
                return out;
            }
            out.push(ch);
            count += 1;
            last_ws = false;
        }
    }
    out.trim_end().to_string()
}

fn is_noisy_global(name: &str) -> bool {
    matches!(
        name,
        "console"
            | "Math"
            | "JSON"
            | "Object"
            | "Array"
            | "Number"
            | "String"
            | "Boolean"
            | "Symbol"
            | "BigInt"
            | "Reflect"
            | "Proxy"
            | "Intl"
            | "Date"
            | "RegExp"
            | "Error"
            | "Promise"
            | "process"
            | "Buffer"
            | "window"
            | "document"
            | "globalThis"
            | "URL"
    )
}

fn is_noisy_call(name: &str) -> bool {
    matches!(
        name,
        "parseInt"
            | "parseFloat"
            | "isNaN"
            | "isFinite"
            | "encodeURI"
            | "decodeURI"
            | "encodeURIComponent"
            | "decodeURIComponent"
            | "setTimeout"
            | "clearTimeout"
            | "setInterval"
            | "clearInterval"
            | "setImmediate"
            | "clearImmediate"
            | "queueMicrotask"
            | "requestAnimationFrame"
            | "cancelAnimationFrame"
            | "String"
            | "Number"
            | "Boolean"
            | "Array"
            | "Object"
            | "Symbol"
            | "BigInt"
            | "Error"
            | "TypeError"
            | "RangeError"
            | "SyntaxError"
            | "ReferenceError"
            | "Date"
            | "RegExp"
            | "Map"
            | "Set"
            | "WeakMap"
            | "WeakSet"
            | "Promise"
            | "super"
    )
}

fn is_noisy_constructor(name: &str) -> bool {
    matches!(
        name,
        "Object"
            | "Array"
            | "String"
            | "Number"
            | "Boolean"
            | "Function"
            | "Error"
            | "TypeError"
            | "RangeError"
            | "SyntaxError"
            | "ReferenceError"
            | "Date"
            | "RegExp"
            | "Map"
            | "Set"
            | "WeakMap"
            | "WeakSet"
            | "Promise"
            | "URL"
            | "URLSearchParams"
            | "Headers"
            | "Request"
            | "Response"
            | "AbortController"
            | "TextEncoder"
            | "TextDecoder"
            | "Uint8Array"
            | "Int32Array"
            | "Float32Array"
            | "ArrayBuffer"
            | "DataView"
    )
}

fn is_noisy_method(name: &str) -> bool {
    matches!(
        name,
        "map"
            | "filter"
            | "reduce"
            | "reduceRight"
            | "forEach"
            | "find"
            | "findIndex"
            | "some"
            | "every"
            | "flat"
            | "flatMap"
            | "slice"
            | "splice"
            | "push"
            | "pop"
            | "shift"
            | "unshift"
            | "concat"
            | "join"
            | "reverse"
            | "sort"
            | "includes"
            | "indexOf"
            | "lastIndexOf"
            | "keys"
            | "values"
            | "entries"
            | "toString"
            | "valueOf"
            | "hasOwnProperty"
            | "trim"
            | "trimStart"
            | "trimEnd"
            | "split"
            | "replace"
            | "replaceAll"
            | "match"
            | "matchAll"
            | "search"
            | "startsWith"
            | "endsWith"
            | "substring"
            | "toLowerCase"
            | "toUpperCase"
            | "padStart"
            | "padEnd"
            | "repeat"
            | "charAt"
            | "charCodeAt"
            | "then"
            | "catch"
            | "finally"
            | "bind"
            | "call"
            | "apply"
            | "get"
            | "set"
            | "has"
            | "delete"
            | "clear"
            | "add"
            | "size"
            | "append"
            | "test"
            | "exec"
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::db::Database;
    use crate::model::Confidence;
    use crate::scanner::scan_repo;

    #[test]
    fn calls_of_short_functions_and_default_values_are_seen() {
        let source = "const one = () => helper(1);
export const two = async (a = start()) => new Motion(a);
class Motion {
    size = () => this.at();
    at(b = other()) {}
}
function go({ c = last() } = {}) {}
const obj = { run: () => done() };
";
        for file in [
            JavaScriptExtractor.extract(source).unwrap(),
            TypeScriptExtractor.extract(source).unwrap(),
        ] {
            let calls: Vec<(&str, &str)> = file
                .edges
                .iter()
                .filter(|edge| edge.kind == EdgeKind::Calls)
                .map(|edge| {
                    let from = edge.src_symbol_index.map_or("", |i| &file.symbols[i].name);
                    (from, edge.dst_name.as_str())
                })
                .collect();
            for call in [
                ("one", "helper"),
                ("two", "start"),
                ("two", "Motion"),
                ("size", "Motion::at"),
                ("at", "other"),
                ("go", "last"),
                ("", "done"),
            ] {
                assert_eq!(calls.iter().filter(|c| **c == call).count(), 1, "{call:?} in {calls:?}");
            }
        }
    }

    #[test]
    fn extracts_js_functions_arrows_classes_commonjs_imports_and_filters_noise() {
        let src = r#"
import { helper } from './utils';
import path from 'node:path';
const fs = require('node:fs');
const { format } = require('./format');
export { thing } from './reexport';

const MAX_RETRIES = 3;
export const DEFAULT_TIMEOUT = 5000;

/**
 * Adds two values after normalizing.
 * @param a first operand
 */
export async function computeTotal(a, b) {
    console.log(a);
    const items = [a, b].map(normalize).filter(Boolean);
    const res = helper(items);
    const lazy = await import('./lazy');
    return parseInt(String(res)) + format(lazy);
}

export const doubleIt = (x) => computeTotal(x, x);

export class Service {
    handler = () => {
        return this.process();
    };

    process() {
        const d = new Date();
        const u = new CustomThing();
        return helper(d, u);
    }
}

exports.legacyFn = function (v) {
    return doubleIt(v);
};

module.exports.otherLegacy = (v) => helper(v);
"#;

        let extracted = JavaScriptExtractor.extract(src).unwrap();

        assert!(extracted
            .symbols
            .iter()
            .any(|s| s.kind == SymbolKind::Const && s.name == "MAX_RETRIES"));
        assert!(extracted
            .symbols
            .iter()
            .any(|s| s.kind == SymbolKind::Const && s.name == "DEFAULT_TIMEOUT"));

        let compute = extracted
            .symbols
            .iter()
            .find(|s| s.kind == SymbolKind::Function && s.name == "computeTotal")
            .unwrap();
        assert!(compute.doc.contains("Adds two values"));
        assert!(!compute.doc.contains("@param"));

        assert!(extracted
            .symbols
            .iter()
            .any(|s| s.kind == SymbolKind::Function && s.name == "doubleIt"));
        assert!(extracted
            .symbols
            .iter()
            .any(|s| s.kind == SymbolKind::Class && s.name == "Service"));
        assert!(extracted
            .symbols
            .iter()
            .any(|s| s.kind == SymbolKind::Method && s.qualified_name == "Service::handler"));
        assert!(extracted
            .symbols
            .iter()
            .any(|s| s.kind == SymbolKind::Method && s.qualified_name == "Service::process"));
        assert!(extracted
            .symbols
            .iter()
            .any(|s| s.kind == SymbolKind::Function && s.name == "legacyFn"));
        assert!(extracted
            .symbols
            .iter()
            .any(|s| s.kind == SymbolKind::Function && s.name == "otherLegacy"));

        // Relative imports become IncludesFile, bare/node: specifiers become Imports.
        assert!(extracted
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::IncludesFile && e.dst_name == "./utils"));
        assert!(extracted
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::IncludesFile && e.dst_name == "./format"));
        assert!(extracted
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::IncludesFile && e.dst_name == "./reexport"));
        assert!(extracted
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::IncludesFile && e.dst_name == "./lazy"));
        assert!(extracted
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::Imports && e.dst_name == "node:path"));
        assert!(extracted
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::Imports && e.dst_name == "node:fs"));

        // `this.process()` inside class arrow field rewrites to `Service::process`.
        assert!(extracted
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::Calls && e.dst_name == "Service::process"));
        // Custom constructor `new CustomThing()` is kept, `new Date()` is filtered.
        assert!(extracted
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::Calls && e.dst_name == "CustomThing"));
        assert!(!extracted.edges.iter().any(|e| e.dst_name == "Date"));
        // Noisy globals/methods/calls filtered out.
        assert!(!extracted.edges.iter().any(|e| e.dst_name == "log"));
        assert!(!extracted.edges.iter().any(|e| e.dst_name == "map"));
        assert!(!extracted.edges.iter().any(|e| e.dst_name == "filter"));
        assert!(!extracted.edges.iter().any(|e| e.dst_name == "parseInt"));
        assert!(!extracted.edges.iter().any(|e| e.dst_name == "require"));
        // Nested callback identifier `normalize` passed to `.map(...)` is not a call,
        // while `helper(...)` and `format(...)` are kept.
        assert!(extracted
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::Calls && e.dst_name == "helper"));
        assert!(extracted
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::Calls && e.dst_name == "format"));
    }

    #[test]
    fn extracts_ts_interfaces_types_enums_namespaces_overloads_and_ambient() {
        let src = r#"
export namespace Core {
    export interface Widget {
        render(width: number): void;
    }

    export type WidgetId = string;

    export enum Mode {
        Fast,
        Accurate,
    }

    export abstract class BaseWidget implements Widget {
        abstract render(width: number): void;
        paint(): void {
            this.render(10);
        }
    }

    export function parse(input: string): number;
    export function parse(input: number): number;
    export function parse(input: string | number): number {
        return coerce(input);
    }
}

declare function extCall(x: string): void;
declare const EXT_FLAG: boolean;
declare module "legacy-mod" {
    export function oldApi(): void;
}
"#;

        let extracted = TypeScriptExtractor.extract(src).unwrap();

        assert!(extracted
            .symbols
            .iter()
            .any(|s| s.kind == SymbolKind::Module && s.qualified_name == "Core"));
        assert!(extracted
            .symbols
            .iter()
            .any(|s| s.kind == SymbolKind::Interface && s.qualified_name == "Core::Widget"));
        assert!(extracted.symbols.iter().any(|s| {
            s.kind == SymbolKind::Method
                && s.qualified_name == "Core::Widget::render"
                && s.is_declaration
        }));
        assert!(extracted
            .symbols
            .iter()
            .any(|s| s.kind == SymbolKind::TypeAlias && s.qualified_name == "Core::WidgetId"));
        assert!(extracted
            .symbols
            .iter()
            .any(|s| s.kind == SymbolKind::Enum && s.qualified_name == "Core::Mode"));
        assert!(extracted
            .symbols
            .iter()
            .any(|s| s.kind == SymbolKind::Class && s.qualified_name == "Core::BaseWidget"));
        assert!(extracted.symbols.iter().any(|s| {
            s.kind == SymbolKind::Method
                && s.qualified_name == "Core::BaseWidget::render"
                && s.is_declaration
        }));
        assert!(extracted.symbols.iter().any(|s| {
            s.kind == SymbolKind::Method
                && s.qualified_name == "Core::BaseWidget::paint"
                && !s.is_declaration
        }));

        let parse_overloads: Vec<&ExtractedSymbol> = extracted
            .symbols
            .iter()
            .filter(|s| s.kind == SymbolKind::Function && s.qualified_name == "Core::parse")
            .collect();
        assert_eq!(parse_overloads.len(), 3);
        assert_eq!(
            parse_overloads.iter().filter(|s| s.is_declaration).count(),
            2
        );
        assert_eq!(
            parse_overloads.iter().filter(|s| !s.is_declaration).count(),
            1
        );

        assert!(extracted.symbols.iter().any(|s| {
            s.kind == SymbolKind::Function && s.name == "extCall" && s.is_declaration
        }));
        assert!(extracted.symbols.iter().any(|s| {
            s.kind == SymbolKind::Const && s.name == "EXT_FLAG" && s.is_declaration
        }));
        assert!(extracted.symbols.iter().any(|s| {
            s.kind == SymbolKind::Function
                && s.qualified_name == "legacy-mod::oldApi"
                && s.is_declaration
        }));
        assert!(extracted
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::Calls && e.dst_name == "Core::BaseWidget::render"));
        assert!(extracted
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::Calls && e.dst_name == "coerce"));
    }

    #[test]
    fn extracts_tsx_components_and_jsx_component_call_edges() {
        let src = r#"
import React from 'react';
import { Button } from './Button';

export function Dashboard({ onSave }: { onSave: () => void }) {
    return (
        <div className="dash">
            <Modal.Header title="Hi" />
            <Button onClick={() => onSave()}>
                <Icon />
            </Button>
        </div>
    );
}

export const Wrapped = memo(() => <Badge />);
"#;

        let extracted = TsxExtractor.extract(src).unwrap();

        let dash_idx = extracted
            .symbols
            .iter()
            .position(|s| s.kind == SymbolKind::Function && s.name == "Dashboard")
            .unwrap();
        assert!(
            extracted.symbols[dash_idx]
                .signature
                .contains("{ onSave }: { onSave: () => void }"),
            "unexpected signature: {}",
            extracted.symbols[dash_idx].signature
        );
        let wrapped_idx = extracted
            .symbols
            .iter()
            .position(|s| s.kind == SymbolKind::Const && s.name == "Wrapped")
            .unwrap();

        // Component renders emitted as Calls; HTML tag `<div>` ignored.
        assert!(extracted.edges.iter().any(|e| {
            e.src_symbol_index == Some(dash_idx)
                && e.kind == EdgeKind::Calls
                && e.dst_name == "Header"
        }));
        assert!(extracted.edges.iter().any(|e| {
            e.src_symbol_index == Some(dash_idx)
                && e.kind == EdgeKind::Calls
                && e.dst_name == "Button"
        }));
        assert!(extracted.edges.iter().any(|e| {
            e.src_symbol_index == Some(dash_idx)
                && e.kind == EdgeKind::Calls
                && e.dst_name == "Icon"
        }));
        assert!(extracted.edges.iter().any(|e| {
            e.src_symbol_index == Some(dash_idx)
                && e.kind == EdgeKind::Calls
                && e.dst_name == "onSave"
        }));
        assert!(!extracted.edges.iter().any(|e| e.dst_name == "div"));

        // `export const Wrapped = memo(() => <Badge />)` attributes calls to `Wrapped`.
        assert!(extracted.edges.iter().any(|e| {
            e.src_symbol_index == Some(wrapped_idx)
                && e.kind == EdgeKind::Calls
                && e.dst_name == "memo"
        }));
        assert!(extracted.edges.iter().any(|e| {
            e.src_symbol_index == Some(wrapped_idx)
                && e.kind == EdgeKind::Calls
                && e.dst_name == "Badge"
        }));
    }

    #[test]
    fn handles_deeply_nested_parens_without_stack_overflow() {
        let depth = 600;
        let src = format!("export function f() {{ return {}1{}; }}", "(".repeat(depth), ")".repeat(depth));
        let extracted = JavaScriptExtractor.extract(&src).unwrap();
        assert!(extracted.symbols.iter().any(|s| s.name == "f"));
    }

    #[test]
    fn preserves_calls_in_long_else_if_and_binary_chains() {
        let mut src = String::from("export function branch(x) {\n");
        for i in 0..800 {
            if i == 0 {
                src.push_str("  if (x === 0) { c0(); }\n");
            } else {
                src.push_str(&format!("  else if (x === {i}) {{ c{i}(); }}\n"));
            }
        }
        src.push_str("  return ");
        for i in 0..800 {
            if i > 0 {
                src.push_str(" + ");
            }
            src.push_str(&format!("b{i}()"));
        }
        src.push_str(";\n}\n");

        let extracted = JavaScriptExtractor.extract(&src).unwrap();
        assert!(extracted
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::Calls && e.dst_name == "c799"));
        assert!(extracted
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::Calls && e.dst_name == "b799"));
    }

    #[test]
    fn handles_utf8_jsdoc_and_truncation_safely() {
        let long_ns = "é".repeat(320);
        let src = format!(
            "/**\n * Résumé détaillé {} fin.\n */\nexport namespace {long_ns} {{ export function action() {{}} }}\n",
            "à".repeat(250)
        );
        let extracted = TypeScriptExtractor.extract(&src).unwrap();
        let ns = extracted
            .symbols
            .iter()
            .find(|s| s.kind == SymbolKind::Module)
            .unwrap();
        assert!(ns.name.starts_with('…'));
        assert!(ns.name.chars().count() <= crate::extract::MAX_NAME_CHARS);
        assert!(ns.doc.starts_with("Résumé"));
        assert!(ns.doc.ends_with('…'));
    }

    #[test]
    fn long_namespaces_with_wide_array_does_not_explode_memory() {
        let mut src = String::new();
        for i in 0..30 {
            src.push_str(&format!("namespace NS_{i}_{} {{\n", "x".repeat(40)));
        }
        src.push_str("export const ARR = [");
        for i in 0..500 {
            if i > 0 {
                src.push(',');
            }
            src.push_str(&i.to_string());
        }
        src.push_str("];\n");
        for _ in 0..30 {
            src.push_str("}\n");
        }
        let extracted = TypeScriptExtractor.extract(&src).unwrap();
        assert!(extracted.symbols.iter().any(|s| s.name == "ARR"));
    }

    #[test]
    fn scanner_indexes_js_ts_tsx_and_skips_node_modules_and_minified() {
        let dir = std::env::temp_dir().join(format!("cairn-js-ts-scan-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src/components")).unwrap();
        std::fs::create_dir_all(dir.join("node_modules/pkg")).unwrap();

        std::fs::write(dir.join("src/legacy.js"), "export function legacy() { return 1; }\n").unwrap();
        std::fs::write(dir.join("src/utils.ts"), "export function util() { return 2; }\n").unwrap();
        std::fs::write(dir.join("src/utils.d.ts"), "export declare function util(): number;\n").unwrap();
        std::fs::write(
            dir.join("src/components/index.tsx"),
            "export function Card() { return <div>ok</div>; }\n",
        )
        .unwrap();
        std::fs::write(
            dir.join("src/app.tsx"),
            "import { legacy } from './legacy';\nimport { util } from './utils.js';\nimport { Card } from './components';\nexport function App() { legacy(); util(); return <Card />; }\n",
        )
        .unwrap();
        std::fs::write(dir.join("node_modules/pkg/index.js"), "export function ignored() {}\n").unwrap();
        std::fs::write(dir.join("src/bundle.min.js"), "function minified(){}\n").unwrap();

        let mut db = Database::open_in_memory().unwrap();
        let report = scan_repo(&dir, &mut db, false).unwrap();
        assert_eq!(report.files_scanned, 5);

        let app_sym = db.find_symbols_by_name("App", None).unwrap().remove(0);
        let legacy_sym = db.find_symbols_by_name("legacy", None).unwrap().remove(0);
        let util_sym = db
            .find_symbols_by_name("util", Some("src/utils.ts"))
            .unwrap()
            .remove(0);
        let card_sym = db.find_symbols_by_name("Card", None).unwrap().remove(0);
        let calls = db.outgoing_edges_for_symbol(app_sym.id).unwrap();
        let legacy_edge = calls.iter().find(|e| e.dst_name == "legacy").unwrap();
        assert_eq!(legacy_edge.confidence, Confidence::Exact);
        assert_eq!(legacy_edge.dst_symbol_id, Some(legacy_sym.id));
        let util_edge = calls.iter().find(|e| e.dst_name == "util").unwrap();
        assert_eq!(util_edge.dst_symbol_id, Some(util_sym.id));
        let card_edge = calls.iter().find(|e| e.dst_name == "Card").unwrap();
        assert_eq!(card_edge.dst_symbol_id, Some(card_sym.id));
        assert!(db.find_symbols_by_name("ignored", None).unwrap().is_empty());
        assert!(db.find_symbols_by_name("minified", None).unwrap().is_empty());

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn keeps_this_calls_for_common_method_names() {
        let src = r#"
export class Store {
    add(v) {
        return this.get(v);
    }
    get(v) {
        return v;
    }
    run(v) {
        return this.add(v);
    }
}
"#;
        let extracted = JavaScriptExtractor.extract(src).unwrap();
        assert!(extracted
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::Calls && e.dst_name == "Store::add"));
        assert!(extracted
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::Calls && e.dst_name == "Store::get"));
    }

    #[test]
    fn extracts_dot_dotdot_require_and_ts_import_equals_require() {
        let js_src = r#"
const selfMod = require('.');
const parentMod = require('..');
"#;
        let js_ex = JavaScriptExtractor.extract(js_src).unwrap();
        assert!(js_ex
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::IncludesFile && e.dst_name == "."));
        assert!(js_ex
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::IncludesFile && e.dst_name == ".."));

        let ts_src = r#"
import foo = require("./foo");
import pkg = require("my-pkg");
export const x = foo;
export const y = pkg;
"#;
        let ts_ex = TypeScriptExtractor.extract(ts_src).unwrap();
        assert!(ts_ex
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::IncludesFile && e.dst_name == "./foo"));
        assert!(ts_ex
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::Imports && e.dst_name == "my-pkg"));
    }
}
