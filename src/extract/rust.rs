use std::collections::HashSet;
use std::rc::Rc;

use anyhow::{Context, Result};
use tree_sitter::{Node, Parser};

use crate::extract::{LanguageExtractor, parse_with_timeout, truncate_name};
use crate::model::{EdgeKind, ExtractedEdge, ExtractedFile, ExtractedSymbol, Language, SymbolKind};

pub struct RustExtractor;

impl LanguageExtractor for RustExtractor {
    fn language(&self) -> Language {
        Language::Rust
    }

    fn extract(&self, source: &str) -> Result<ExtractedFile> {
        let mut parser = Parser::new();
        parser
            .set_language(&tree_sitter_rust::LANGUAGE.into())
            .context("failed to load tree-sitter Rust grammar")?;

        let tree = parse_with_timeout(&mut parser, source, "Rust")?;

        let mut ctx = WalkCtx {
            source,
            file: ExtractedFile::default(),
            seen_edges: HashSet::new(),
        };

        ctx.walk_iterative(tree.root_node());
        Ok(ctx.file)
    }
}

const MAX_AST_DEPTH: usize = 512;

struct WalkFrame<'tree> {
    node: Node<'tree>,
    parent_symbol_index: Option<usize>,
    current_impl_type: Option<Rc<str>>,
    enclosing_callable_index: Option<usize>,
    depth: usize,
    doc: String,
}

struct WalkCtx<'a> {
    source: &'a str,
    file: ExtractedFile,
    seen_edges: HashSet<(Option<usize>, EdgeKind, String, u32)>,
}

impl<'a> WalkCtx<'a> {
    /// Iterative AST traversal backed by an explicit heap stack with a strict depth cap
    /// and O(1) slice-based doc collection (avoiding O(depth) `prev_sibling()` calls).
    fn walk_iterative<'tree>(&mut self, root: Node<'tree>) {
        let mut stack = vec![WalkFrame {
            node: root,
            parent_symbol_index: None,
            current_impl_type: None,
            enclosing_callable_index: None,
            depth: 0,
            doc: String::new(),
        }];

        while let Some(frame) = stack.pop() {
            let node = frame.node;
            let parent_symbol_index = frame.parent_symbol_index;
            let current_impl_type = frame.current_impl_type;
            let enclosing_callable_index = frame.enclosing_callable_index;
            let depth = frame.depth;
            let doc = frame.doc;

            if depth > MAX_AST_DEPTH {
                continue;
            }

            match node.kind() {
                "function_item" | "function_signature_item" => {
                    let name = node
                        .child_by_field_name("name")
                        .and_then(|n| self.node_text(n))
                        .unwrap_or_default();

                    if !name.is_empty() {
                        // A nested `fn` inside a method body is a free helper function,
                        // not a method on the enclosing impl type.
                        let is_method =
                            enclosing_callable_index.is_none() && current_impl_type.is_some();
                        let sym_kind = if is_method {
                            SymbolKind::Method
                        } else {
                            SymbolKind::Function
                        };
                        let qualified_name = if is_method {
                            format!("{}::{name}", current_impl_type.as_deref().unwrap())
                        } else {
                            name.clone()
                        };
                        let idx = self.push_symbol(
                            node,
                            parent_symbol_index,
                            sym_kind,
                            name,
                            qualified_name,
                            doc,
                            node.kind() == "function_signature_item",
                        );

                        if depth < MAX_AST_DEPTH
                            && let Some(body) = node.child_by_field_name("body")
                        {
                            stack.push(WalkFrame {
                                node: body,
                                parent_symbol_index: Some(idx),
                                current_impl_type,
                                enclosing_callable_index: Some(idx),
                                depth: depth + 1,
                                doc: String::new(),
                            });
                        }
                        continue;
                    }
                }
                "struct_item" => {
                    self.handle_simple_item(node, parent_symbol_index, SymbolKind::Struct, doc);
                    continue;
                }
                "enum_item" => {
                    self.handle_simple_item(node, parent_symbol_index, SymbolKind::Enum, doc);
                    continue;
                }
                "type_item" => {
                    self.handle_simple_item(node, parent_symbol_index, SymbolKind::TypeAlias, doc);
                    continue;
                }
                "const_item" => {
                    let idx =
                        self.handle_simple_item(node, parent_symbol_index, SymbolKind::Const, doc);
                    if depth < MAX_AST_DEPTH
                        && let Some(val) = node.child_by_field_name("value")
                    {
                        stack.push(WalkFrame {
                            node: val,
                            parent_symbol_index: idx.or(parent_symbol_index),
                            current_impl_type,
                            enclosing_callable_index: idx.or(enclosing_callable_index),
                            depth: depth + 1,
                            doc: String::new(),
                        });
                    }
                    continue;
                }
                "static_item" => {
                    let idx =
                        self.handle_simple_item(node, parent_symbol_index, SymbolKind::Static, doc);
                    if depth < MAX_AST_DEPTH
                        && let Some(val) = node.child_by_field_name("value")
                    {
                        stack.push(WalkFrame {
                            node: val,
                            parent_symbol_index: idx.or(parent_symbol_index),
                            current_impl_type,
                            enclosing_callable_index: idx.or(enclosing_callable_index),
                            depth: depth + 1,
                            doc: String::new(),
                        });
                    }
                    continue;
                }
                "macro_definition" => {
                    self.handle_simple_item(node, parent_symbol_index, SymbolKind::Macro, doc);
                    continue;
                }
                "trait_item" => {
                    let name = node
                        .child_by_field_name("name")
                        .and_then(|n| self.node_text(n))
                        .unwrap_or_default();
                    if !name.is_empty() {
                        let idx = self.push_symbol(
                            node,
                            parent_symbol_index,
                            SymbolKind::Trait,
                            name.clone(),
                            name.clone(),
                            doc,
                            false,
                        );
                        if depth < MAX_AST_DEPTH
                            && let Some(body) = node.child_by_field_name("body")
                        {
                            stack.push(WalkFrame {
                                node: body,
                                parent_symbol_index: Some(idx),
                                current_impl_type: Some(Rc::from(truncate_name(&name))),
                                enclosing_callable_index: None,
                                depth: depth + 1,
                                doc: String::new(),
                            });
                        }
                        continue;
                    }
                }
                "mod_item" => {
                    let name = node
                        .child_by_field_name("name")
                        .and_then(|n| self.node_text(n))
                        .unwrap_or_default();
                    if !name.is_empty() {
                        let idx = self.push_symbol(
                            node,
                            parent_symbol_index,
                            SymbolKind::Module,
                            name.clone(),
                            name,
                            doc,
                            false,
                        );
                        if depth < MAX_AST_DEPTH
                            && let Some(body) = node.child_by_field_name("body")
                        {
                            stack.push(WalkFrame {
                                node: body,
                                parent_symbol_index: Some(idx),
                                current_impl_type: None,
                                enclosing_callable_index: None,
                                depth: depth + 1,
                                doc: String::new(),
                            });
                        }
                        continue;
                    }
                }
                "impl_item" => {
                    let raw_type = node
                        .child_by_field_name("type")
                        .and_then(|n| self.node_text(n))
                        .unwrap_or_default();
                    let base_type = base_type_name(&raw_type);
                    let trait_name = node
                        .child_by_field_name("trait")
                        .and_then(|n| self.node_text(n))
                        .map(|t| base_type_name(&t));

                    let impl_label = match trait_name {
                        Some(tr) if !tr.is_empty() => format!("impl {tr} for {base_type}"),
                        _ => format!("impl {base_type}"),
                    };

                    let idx = if !base_type.is_empty() {
                        Some(self.push_symbol(
                            node,
                            parent_symbol_index,
                            SymbolKind::Impl,
                            impl_label.clone(),
                            impl_label,
                            doc,
                            false,
                        ))
                    } else {
                        parent_symbol_index
                    };

                    let next_impl_type = if base_type.is_empty() {
                        current_impl_type
                    } else {
                        Some(Rc::from(truncate_name(&base_type)))
                    };

                    if depth < MAX_AST_DEPTH
                        && let Some(body) = node.child_by_field_name("body")
                    {
                        stack.push(WalkFrame {
                            node: body,
                            parent_symbol_index: idx,
                            current_impl_type: next_impl_type,
                            enclosing_callable_index: None,
                            depth: depth + 1,
                            doc: String::new(),
                        });
                    }
                    continue;
                }
                "call_expression" => {
                    if let Some(func_node) = node.child_by_field_name("function") {
                        let line = node.start_position().row as u32 + 1;
                        let src = enclosing_callable_index.or(parent_symbol_index);

                        match func_node.kind() {
                            "identifier" => {
                                if let Some(name) = self.node_text(func_node)
                                    && !is_noisy_call(&name)
                                {
                                    self.push_edge(src, name, EdgeKind::Calls, line);
                                }
                            }
                            "scoped_identifier" => {
                                if let Some(raw) = self.node_text(func_node) {
                                    let dst = rewrite_scoped_call(
                                        &raw,
                                        current_impl_type.as_deref(),
                                    );
                                    let tail = dst.rsplit("::").next().unwrap_or(&dst);
                                    if !dst.is_empty()
                                        && !is_noisy_call(&dst)
                                        && !is_noisy_call(tail)
                                    {
                                        self.push_edge(src, dst, EdgeKind::Calls, line);
                                    }
                                }
                            }
                            "field_expression" => {
                                if let Some(field) = func_node.child_by_field_name("field")
                                    && let Some(name) = self.node_text(field)
                                    && !is_noisy_call(&name)
                                {
                                    self.push_edge(src, name, EdgeKind::Calls, line);
                                }
                            }
                            _ => {}
                        }
                    }
                }
                "macro_invocation" => {
                    if let Some(macro_node) = node.child_by_field_name("macro")
                        && let Some(macro_name) = self.node_text(macro_node)
                    {
                        let line = node.start_position().row as u32 + 1;
                        let src = enclosing_callable_index.or(parent_symbol_index);
                        let mut cursor = node.walk();
                        let tree_node = node
                            .children(&mut cursor)
                            .find(|c| c.kind() == "token_tree");
                        if let Some(tt) = tree_node {
                            if matches!(
                                macro_name.as_str(),
                                "include_str" | "include_bytes" | "include"
                            ) {
                                if let Some(path) = self.find_first_direct_string_literal(tt) {
                                    self.push_edge(src, path, EdgeKind::IncludesFile, line);
                                }
                            } else if macro_name == "concat" {
                                self.extract_nested_includes(tt, src);
                            } else {
                                self.extract_macro_calls(tt, src, current_impl_type.as_deref());
                            }
                        }
                    }
                    continue;
                }
                "use_declaration" => {
                    if let Some(raw) = self.node_text(node) {
                        let cleaned = clean_use_path(&raw);
                        if !cleaned.is_empty() {
                            let line = node.start_position().row as u32 + 1;
                            let src = enclosing_callable_index.or(parent_symbol_index);
                            self.push_edge(src, cleaned, EdgeKind::Imports, line);
                        }
                    }
                    continue;
                }
                _ => {}
            }

            let is_flat_else_if = node.kind() == "else_clause";
            if !is_flat_else_if && depth >= MAX_AST_DEPTH {
                continue;
            }
            let mut cursor = node.walk();
            let children: Vec<Node> = node.children(&mut cursor).collect();
            for i in (0..children.len()).rev() {
                let child = children[i];
                let child_doc = if is_rust_doc_target(child.kind()) {
                    extract_doc_from_slice(&children, i, self.source)
                } else {
                    String::new()
                };
                // Do not inflate nesting depth for `else if` chains.
                let next_depth = if child.kind() == "else_clause"
                    || (is_flat_else_if && child.kind() == "if_expression")
                {
                    depth
                } else {
                    depth + 1
                };
                stack.push(WalkFrame {
                    node: child,
                    parent_symbol_index,
                    current_impl_type: current_impl_type.clone(),
                    enclosing_callable_index,
                    depth: next_depth,
                    doc: child_doc,
                });
            }
        }
    }

    fn handle_simple_item(
        &mut self,
        node: Node,
        parent_symbol_index: Option<usize>,
        sym_kind: SymbolKind,
        doc: String,
    ) -> Option<usize> {
        let name = node
            .child_by_field_name("name")
            .and_then(|n| self.node_text(n))?;
        if name.is_empty() {
            return None;
        }
        Some(self.push_symbol(
            node,
            parent_symbol_index,
            sym_kind,
            name.clone(),
            name,
            doc,
            false,
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn push_symbol(
        &mut self,
        node: Node,
        parent_index: Option<usize>,
        kind: SymbolKind,
        name: String,
        qualified_name: String,
        doc: String,
        is_declaration: bool,
    ) -> usize {
        let start_line = node.start_position().row as u32 + 1;
        let end_line = node.end_position().row as u32 + 1;
        let signature = extract_signature(node, self.source);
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
    ) {
        let key = (src_symbol_index, kind, dst_name.clone(), line);
        if self.seen_edges.insert(key) {
            self.file.edges.push(ExtractedEdge {
                src_symbol_index,
                dst_name,
                kind,
                line,
            });
        }
    }

    fn node_text(&self, node: Node) -> Option<String> {
        let slice = self.source.get(node.start_byte()..node.end_byte())?;
        Some(slice.to_string())
    }

    /// Extracts `include_str!("...")` / `include_bytes!("...")` / `include!("...")`
    /// nested inside `concat!(...)`, without descending into unrelated macros like `env!`.
    fn extract_nested_includes(&mut self, tree: Node, src: Option<usize>) {
        let mut cursor = tree.walk();
        let children: Vec<Node> = tree.children(&mut cursor).collect();
        let mut i = 0;
        while i + 2 < children.len() {
            if children[i].kind() == "identifier"
                && children[i + 1].kind() == "!"
                && children[i + 2].kind() == "token_tree"
            {
                if let Some(name) = self.node_text(children[i])
                    && matches!(name.as_str(), "include_str" | "include_bytes" | "include")
                    && let Some(path) = self.find_first_direct_string_literal(children[i + 2])
                {
                    let line = children[i].start_position().row as u32 + 1;
                    self.push_edge(src, path, EdgeKind::IncludesFile, line);
                }
                i += 3;
                continue;
            }
            i += 1;
        }
    }

    /// Finds the first string literal argument inside a macro `token_tree`,
    /// handling `concat!(env!("CARGO_MANIFEST_DIR"), "/shaders/a.wgsl")` cleanly
    /// without emitting `CARGO_MANIFEST_DIR`.
    fn find_first_direct_string_literal(&self, root_tt: Node) -> Option<String> {
        let mut cursor = root_tt.walk();
        let children: Vec<Node> = root_tt.children(&mut cursor).collect();
        let mut i = 0;
        let mut skipped_env = false;
        let mut parts: Vec<String> = Vec::new();
        while i < children.len() {
            let ch = children[i];
            if ch.kind() == "identifier"
                && i + 2 < children.len()
                && children[i + 1].kind() == "!"
                && children[i + 2].kind() == "token_tree"
            {
                let mname = self.node_text(ch).unwrap_or_default();
                if mname == "concat" {
                    if let Some(joined) = self.find_first_direct_string_literal(children[i + 2]) {
                        return Some(joined);
                    }
                } else if mname == "env" {
                    skipped_env = true;
                }
                i += 3;
                continue;
            }
            if (ch.kind() == "string_literal" || ch.kind() == "raw_string_literal")
                && let Some(raw) = self.node_text(ch)
                && let Some(unquoted) = unquote_rust_string(&raw)
            {
                parts.push(unquoted);
            }
            i += 1;
        }
        if parts.is_empty() {
            return None;
        }
        let mut joined = parts.join("");
        if skipped_env && let Some(stripped) = joined.strip_prefix('/') {
            joined = stripped.to_string();
        }
        Some(joined)
    }

    /// Heuristic extraction of function/method calls hidden inside raw macro token trees
    /// (e.g., `assert_eq!(checked(), 2)`, `vec![compute()]`, `println!("{}", fmt_val())`).
    fn extract_macro_calls(
        &mut self,
        root_tt: Node,
        src: Option<usize>,
        current_impl_type: Option<&str>,
    ) {
        let mut stack = vec![root_tt];
        while let Some(tt) = stack.pop() {
            let mut cursor = tt.walk();
            let children: Vec<Node> = tt.children(&mut cursor).collect();
            let mut i = 0;
            while i < children.len() {
                let ch = children[i];
                if ch.kind() == "token_tree" {
                    stack.push(ch);
                    i += 1;
                    continue;
                }

                // Skip nested macro invocations (`foo!(...)`) as macro calls themselves,
                // while still descending into their argument token tree.
                if ch.kind() == "identifier"
                    && i + 2 < children.len()
                    && children[i + 1].kind() == "!"
                    && children[i + 2].kind() == "token_tree"
                {
                    stack.push(children[i + 2]);
                    i += 3;
                    continue;
                }

                // Match `ident ( ... )` or `Type::ident ( ... )`.
                if ch.kind() == "identifier"
                    && i + 1 < children.len()
                    && children[i + 1].kind() == "token_tree"
                    && self
                        .source
                        .get(children[i + 1].start_byte()..children[i + 1].end_byte())
                        .is_some_and(|s| s.starts_with('('))
                {
                    let line = ch.start_position().row as u32 + 1;
                    let name = self.node_text(ch).unwrap_or_default();
                    let dst = if i >= 2
                        && children[i - 1].kind() == "::"
                        && children[i - 2].kind() == "identifier"
                    {
                        let prefix = self.node_text(children[i - 2]).unwrap_or_default();
                        rewrite_scoped_call(&format!("{prefix}::{name}"), current_impl_type)
                    } else {
                        name
                    };
                    let tail = dst.rsplit("::").next().unwrap_or(&dst);
                    if !dst.is_empty() && !is_noisy_call(&dst) && !is_noisy_call(tail) {
                        self.push_edge(src, dst, EdgeKind::Calls, line);
                    }
                    stack.push(children[i + 1]);
                    i += 2;
                    continue;
                }

                i += 1;
            }
        }
    }
}

fn extract_signature(node: Node, source: &str) -> String {
    let start = node.start_byte();
    let end = node.end_byte().min(source.len());
    let Some(raw) = source.get(start..end) else {
        return String::new();
    };

    let cut = raw
        .find('{')
        .into_iter()
        .chain(raw.find(';'))
        .min()
        .or_else(|| raw.find('\n'))
        .unwrap_or(raw.len());

    let collapsed = collapse_ws(&raw[..cut]);
    truncate_chars(&collapsed, 140)
}

fn is_rust_doc_target(kind: &str) -> bool {
    matches!(
        kind,
        "function_item"
            | "function_signature_item"
            | "struct_item"
            | "enum_item"
            | "type_item"
            | "const_item"
            | "static_item"
            | "macro_definition"
            | "trait_item"
            | "mod_item"
            | "impl_item"
    )
}

/// O(1)-indexed sibling backward scan over the already-collected `children` slice
/// (avoids tree-sitter's O(depth) `prev_sibling()`).
fn extract_doc_from_slice(children: &[Node], idx: usize, source: &str) -> String {
    let mut lines = Vec::new();
    let mut j = idx;
    while j > 0 {
        j -= 1;
        let sib = children[j];
        match sib.kind() {
            "line_comment" => {
                if let Some(text) = source.get(sib.start_byte()..sib.end_byte()) {
                    let trimmed = text.trim();
                    if let Some(rest) = trimmed
                        .strip_prefix("///")
                        .or_else(|| trimmed.strip_prefix("//!"))
                    {
                        lines.push(rest.trim().to_string());
                    } else {
                        break;
                    }
                } else {
                    break;
                }
            }
            "attribute_item" => {
                // Skip attributes sitting between doc comments and the item.
            }
            _ => break,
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

fn base_type_name(raw: &str) -> String {
    let mut s = raw.trim();
    loop {
        if let Some(rest) = s.strip_prefix('&') {
            s = rest.trim_start();
            continue;
        }
        if let Some(rest) = s.strip_prefix('\'') {
            let end = rest
                .find(|c: char| !c.is_alphanumeric() && c != '_')
                .unwrap_or(rest.len());
            s = rest[end..].trim_start();
            continue;
        }
        if let Some(rest) = s.strip_prefix("mut")
            && rest.starts_with(char::is_whitespace)
        {
            s = rest.trim_start();
            continue;
        }
        if let Some(rest) = s.strip_prefix("dyn")
            && rest.starts_with(char::is_whitespace)
        {
            s = rest.trim_start();
            continue;
        }
        break;
    }
    let before_generics = s.split('<').next().unwrap_or(s).trim();
    before_generics
        .rsplit("::")
        .next()
        .unwrap_or(before_generics)
        .trim()
        .to_string()
}

fn rewrite_scoped_call(raw: &str, current_impl_type: Option<&str>) -> String {
    let mut segments: Vec<&str> = raw
        .split("::")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .collect();
    if segments.is_empty() {
        return String::new();
    }

    if segments.first() == Some(&"Self")
        && let Some(ty) = current_impl_type
    {
        segments[0] = ty;
    }

    let len = segments.len();
    if len >= 2 {
        format!("{}::{}", segments[len - 2], segments[len - 1])
    } else {
        segments[0].to_string()
    }
}

fn clean_use_path(raw: &str) -> String {
    let mut s = raw.trim();
    if let Some(rest) = s.strip_prefix("pub(") {
        if let Some(idx) = rest.find(')') {
            s = rest[idx + 1..].trim();
        }
    } else if let Some(rest) = s.strip_prefix("pub ") {
        s = rest.trim();
    }
    if let Some(rest) = s.strip_prefix("use ") {
        s = rest.trim();
    }
    if let Some(rest) = s.strip_suffix(';') {
        s = rest.trim();
    }
    let collapsed = collapse_ws(s);
    truncate_chars(&collapsed, 120)
}

fn unquote_rust_string(raw: &str) -> Option<String> {
    let s = raw.trim();
    if let Some(rest) = s.strip_prefix('r') {
        let hashes = rest.bytes().take_while(|&b| b == b'#').count();
        let after_hashes = &rest[hashes..];
        let inner = after_hashes.strip_prefix('"')?;
        let suffix = format!("\"{}", "#".repeat(hashes));
        let inner = inner.strip_suffix(&suffix)?;
        return Some(inner.to_string());
    }
    if s.starts_with('"') && s.ends_with('"') && s.len() >= 2 {
        return Some(s[1..s.len() - 1].to_string());
    }
    None
}

fn collapse_ws(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn truncate_chars(s: &str, max_chars: usize) -> String {
    let mut iter = s.char_indices();
    if let Some((byte_idx, _)) = iter.nth(max_chars) {
        s[..byte_idx].to_string()
    } else {
        s.to_string()
    }
}

fn is_noisy_call(name: &str) -> bool {
    matches!(
        name,
        "Ok" | "Err"
            | "Some"
            | "None"
            | "vec"
            | "format"
            | "println"
            | "eprintln"
            | "assert"
            | "assert_eq"
            | "assert_ne"
            | "debug_assert"
            | "panic"
            | "todo"
            | "unreachable"
            | "clone"
            | "into"
            | "from"
            | "unwrap"
            | "expect"
            | "len"
            | "is_empty"
            | "push"
            | "iter"
            | "into_iter"
            | "collect"
            | "map"
            | "filter"
            | "as_str"
            | "to_string"
            | "to_owned"
            | "default"
            | "drop"
            | "borrow"
            | "deref"
            | "as_ref"
            | "as_mut"
            | "eq"
            | "ne"
            | "cmp"
            | "partial_cmp"
            | "and_then"
            | "or_else"
            | "unwrap_or"
            | "unwrap_or_else"
            | "unwrap_or_default"
            | "ok"
            | "err"
            | "is_some"
            | "is_none"
            | "is_ok"
            | "is_err"
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extracts_structs_impl_methods_calls_imports_and_includes() {
        let src = r#"
use crate::rendu::palette;
pub use std::collections::HashMap;

const SHADER: &str = include_str!("../shaders/peint.wgsl");

/// État du moteur de peinture.
/// Gère les pinceaux et l'épaisseur.
#[derive(Debug)]
pub struct MoteurPeinture<T> {
    valeur: T,
}

impl<T> MoteurPeinture<T> {
    /// Crée une nouvelle instance avec réglage initial.
    pub fn nouveau(valeur: T) -> Self {
        let res = Self::calculer_base(valeur);
        let _ = vec![1, 2, 3];
        res.clone();
        Self { valeur: res }
    }

    fn calculer_base(v: T) -> T {
        auxiliaire();
        v
    }
}

fn auxiliaire() {}
"#;

        let extracted = RustExtractor.extract(src).expect("extract should succeed");

        let struct_sym = extracted
            .symbols
            .iter()
            .find(|s| s.kind == SymbolKind::Struct && s.name == "MoteurPeinture")
            .expect("should find struct MoteurPeinture");
        assert!(struct_sym.doc.contains("État du moteur de peinture."));
        assert!(struct_sym.doc.contains("Gère les pinceaux"));

        let nouveau_sym = extracted
            .symbols
            .iter()
            .find(|s| s.kind == SymbolKind::Method && s.name == "nouveau")
            .expect("should find method nouveau");
        assert_eq!(nouveau_sym.qualified_name, "MoteurPeinture::nouveau");
        assert!(nouveau_sym.doc.contains("réglage initial"));

        let has_self_rewrite = extracted.edges.iter().any(|e| {
            e.kind == EdgeKind::Calls && e.dst_name == "MoteurPeinture::calculer_base"
        });
        assert!(
            has_self_rewrite,
            "expected Self:: rewrite to MoteurPeinture::calculer_base"
        );

        let has_aux_call = extracted
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::Calls && e.dst_name == "auxiliaire");
        assert!(has_aux_call, "expected call edge to auxiliaire");

        let has_noisy = extracted
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::Calls && (e.dst_name == "clone" || e.dst_name == "vec"));
        assert!(!has_noisy, "noisy calls should be filtered out");

        let has_include = extracted
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::IncludesFile && e.dst_name == "../shaders/peint.wgsl");
        assert!(has_include, "expected IncludesFile edge for peint.wgsl");

        let has_import = extracted
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::Imports && e.dst_name == "crate::rendu::palette");
        assert!(
            has_import,
            "expected Imports edge for crate::rendu::palette"
        );

        let has_pub_import = extracted
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::Imports && e.dst_name == "std::collections::HashMap");
        assert!(has_pub_import, "expected Imports edge for HashMap");
    }

    #[test]
    fn handles_utf8_truncation_safely() {
        let long_doc = "é".repeat(250);
        let src = format!("/// {long_doc}\npub fn fonction_accentuee() {{}}\n");
        let extracted = RustExtractor.extract(&src).expect("extract should succeed");
        let sym = extracted
            .symbols
            .iter()
            .find(|s| s.name == "fonction_accentuee")
            .expect("should find fn");
        assert_eq!(sym.doc.chars().count(), 200);
    }

    #[test]
    fn extracts_includes_inside_concat() {
        let src = r#"
pub const FORWARD_SOURCE: &str = concat!(
    include_str!("../shaders/pbr_brdf.wgsl"),
    "\n",
    include_str!("../shaders/suspension.wgsl"),
);
"#;
        let extracted = RustExtractor.extract(src).expect("extract should succeed");
        let includes: Vec<&str> = extracted
            .edges
            .iter()
            .filter(|e| e.kind == EdgeKind::IncludesFile)
            .map(|e| e.dst_name.as_str())
            .collect();
        assert_eq!(
            includes,
            vec!["../shaders/pbr_brdf.wgsl", "../shaders/suspension.wgsl"]
        );
    }

    #[test]
    fn resolves_env_concat_in_include_str() {
        let src = r#"
const S: &str = include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/shaders/a.wgsl"));
"#;
        let extracted = RustExtractor.extract(src).expect("extract should succeed");
        let includes: Vec<&str> = extracted
            .edges
            .iter()
            .filter(|e| e.kind == EdgeKind::IncludesFile)
            .map(|e| e.dst_name.as_str())
            .collect();
        assert_eq!(includes, vec!["shaders/a.wgsl"]);
    }

    #[test]
    fn deeply_nested_functions_finish_quickly_without_quadratic_dos() {
        let depth = 5_000;
        let mut src = String::with_capacity(depth * 8);
        for _ in 0..depth {
            src.push_str("fn a(){");
        }
        for _ in 0..depth {
            src.push('}');
        }
        let start = std::time::Instant::now();
        let extracted = RustExtractor.extract(&src).expect("extract should succeed");
        assert!(start.elapsed() < std::time::Duration::from_secs(2));
        assert!(!extracted.symbols.is_empty());
    }

    #[test]
    fn preserves_calls_in_long_else_if_chain() {
        let mut src = String::from("fn dispatch(x: i32) {\n    if cond_0(x) { act_0(); }\n");
        for i in 1..300 {
            src.push_str(&format!("    else if cond_{i}(x) {{ act_{i}(); }}\n"));
        }
        src.push_str("}\n");

        let extracted = RustExtractor.extract(&src).expect("extract should succeed");
        let calls: HashSet<&str> = extracted
            .edges
            .iter()
            .filter(|e| e.kind == EdgeKind::Calls)
            .map(|e| e.dst_name.as_str())
            .collect();
        assert!(calls.contains("cond_299"), "expected cond_299 in extracted calls");
        assert!(calls.contains("act_299"), "expected act_299 in extracted calls");
        assert_eq!(calls.len(), 600);
    }

    #[test]
    fn extracts_trait_method_signatures() {
        let src = r#"
pub trait LanguageExtractor {
    fn language(&self) -> Language;
    fn extract(&self, source: &str) -> Result<ExtractedFile>;
}
"#;
        let extracted = RustExtractor.extract(src).expect("extract should succeed");
        let lang_sig = extracted
            .symbols
            .iter()
            .find(|s| {
                s.kind == SymbolKind::Method && s.qualified_name == "LanguageExtractor::language"
            })
            .expect("should find LanguageExtractor::language");
        assert!(lang_sig.parent_index.is_some());
        let extract_sig = extracted
            .symbols
            .iter()
            .find(|s| {
                s.kind == SymbolKind::Method && s.qualified_name == "LanguageExtractor::extract"
            })
            .expect("should find LanguageExtractor::extract");
        assert!(extract_sig.parent_index.is_some());
    }

    #[test]
    fn strips_lifetime_and_mut_from_impl_target() {
        let src = r#"
impl<'a> Show for &'a mut Foo<i32> {
    fn show(&self) {
        fn inner() {}
        inner();
    }
}
"#;
        let extracted = RustExtractor.extract(src).expect("extract should succeed");
        assert!(
            extracted
                .symbols
                .iter()
                .any(|s| s.kind == SymbolKind::Method && s.qualified_name == "Foo::show")
        );
        let inner = extracted
            .symbols
            .iter()
            .find(|s| s.name == "inner")
            .expect("should find inner");
        assert_eq!(inner.kind, SymbolKind::Function);
        assert_eq!(inner.qualified_name, "inner");
    }

    #[test]
    fn extracts_calls_inside_macros() {
        let src = r#"
fn checked() -> i32 { 2 }
fn run_tests() {
    assert_eq!(checked(), 2);
    let _v = vec![helper_val()];
    println!("{}", fmt_val());
}
"#;
        let extracted = RustExtractor.extract(src).expect("extract should succeed");
        let calls: Vec<&str> = extracted
            .edges
            .iter()
            .filter(|e| e.kind == EdgeKind::Calls)
            .map(|e| e.dst_name.as_str())
            .collect();
        assert!(calls.contains(&"checked"), "expected checked in {calls:?}");
        assert!(calls.contains(&"helper_val"), "expected helper_val in {calls:?}");
        assert!(calls.contains(&"fmt_val"), "expected fmt_val in {calls:?}");
    }

    #[test]
    fn handles_deeply_nested_parens_without_stack_overflow() {
        let depth = 10_000;
        let mut src = String::with_capacity(depth * 2 + 32);
        src.push_str("fn deep() { let _ = ");
        for _ in 0..depth {
            src.push('(');
        }
        src.push('1');
        for _ in 0..depth {
            src.push(')');
        }
        src.push_str("; }\n");

        let extracted = RustExtractor.extract(&src).expect("extract should succeed");
        assert!(extracted.symbols.iter().any(|s| s.name == "deep"));
    }

    #[test]
    fn long_impl_name_with_wide_array_does_not_explode_memory() {
        let huge_type = format!("T{}", "A".repeat(50_000));
        let arr = (0..10_000).map(|_| "0").collect::<Vec<_>>().join(",");
        let src = format!("impl {huge_type} {{ fn f() {{ let _ = [{arr}]; }} }}\n");
        let extracted = RustExtractor.extract(&src).expect("extract should succeed");
        assert!(extracted.symbols.iter().any(|s| s.name == "f"));
        for sym in &extracted.symbols {
            assert!(sym.name.chars().count() <= crate::extract::MAX_NAME_CHARS);
            assert!(sym.qualified_name.chars().count() <= crate::extract::MAX_NAME_CHARS);
        }
    }
}
