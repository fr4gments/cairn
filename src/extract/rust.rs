use std::collections::HashSet;

use anyhow::{Context, Result};
use tree_sitter::{Node, Parser};

use crate::extract::LanguageExtractor;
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

        let tree = parser
            .parse(source, None)
            .context("tree-sitter failed to parse Rust source")?;

        let mut ctx = WalkCtx {
            source,
            file: ExtractedFile::default(),
            seen_edges: HashSet::new(),
        };

        ctx.walk(tree.root_node(), None, None, None);
        Ok(ctx.file)
    }
}

struct WalkCtx<'a> {
    source: &'a str,
    file: ExtractedFile,
    seen_edges: HashSet<(Option<usize>, EdgeKind, String, u32)>,
}

impl<'a> WalkCtx<'a> {
    fn walk(
        &mut self,
        node: Node,
        parent_symbol_index: Option<usize>,
        current_impl_type: Option<&str>,
        enclosing_callable_index: Option<usize>,
    ) {
        let kind = node.kind();

        match kind {
            "function_item" | "function_signature_item" => {
                let name = node
                    .child_by_field_name("name")
                    .and_then(|n| self.node_text(n))
                    .unwrap_or_default();

                if !name.is_empty() {
                    let is_method = current_impl_type.is_some();
                    let sym_kind = if is_method {
                        SymbolKind::Method
                    } else {
                        SymbolKind::Function
                    };
                    let qualified_name = match current_impl_type {
                        Some(ty) => format!("{ty}::{name}"),
                        None => name.to_string(),
                    };
                    let idx = self.push_symbol(node, parent_symbol_index, sym_kind, name, qualified_name);

                    if let Some(body) = node.child_by_field_name("body") {
                        self.walk(body, Some(idx), current_impl_type, Some(idx));
                    }
                    return;
                }
            }
            "struct_item" => {
                self.handle_simple_item(node, parent_symbol_index, SymbolKind::Struct);
                return;
            }
            "enum_item" => {
                self.handle_simple_item(node, parent_symbol_index, SymbolKind::Enum);
                return;
            }
            "type_item" => {
                self.handle_simple_item(node, parent_symbol_index, SymbolKind::TypeAlias);
                return;
            }
            "const_item" => {
                let idx = self.handle_simple_item(node, parent_symbol_index, SymbolKind::Const);
                if let Some(val) = node.child_by_field_name("value") {
                    self.walk(val, idx.or(parent_symbol_index), current_impl_type, idx.or(enclosing_callable_index));
                }
                return;
            }
            "static_item" => {
                let idx = self.handle_simple_item(node, parent_symbol_index, SymbolKind::Static);
                if let Some(val) = node.child_by_field_name("value") {
                    self.walk(val, idx.or(parent_symbol_index), current_impl_type, idx.or(enclosing_callable_index));
                }
                return;
            }
            "macro_definition" => {
                self.handle_simple_item(node, parent_symbol_index, SymbolKind::Macro);
                return;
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
                    );
                    if let Some(body) = node.child_by_field_name("body") {
                        self.walk(body, Some(idx), Some(&name), None);
                    }
                    return;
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
                    );
                    if let Some(body) = node.child_by_field_name("body") {
                        self.walk(body, Some(idx), None, None);
                    }
                    return;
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
                    ))
                } else {
                    parent_symbol_index
                };

                let next_impl_type = if base_type.is_empty() {
                    current_impl_type
                } else {
                    Some(base_type.as_str())
                };

                if let Some(body) = node.child_by_field_name("body") {
                    self.walk(body, idx, next_impl_type, None);
                }
                return;
            }
            "call_expression" => {
                if let Some(func_node) = node.child_by_field_name("function") {
                    let line = node.start_position().row as u32 + 1;
                    let src = enclosing_callable_index.or(parent_symbol_index);

                    match func_node.kind() {
                        "identifier" => {
                            if let Some(name) = self.node_text(func_node) {
                                if !is_noisy_call(&name) {
                                    self.push_edge(src, name, EdgeKind::Calls, line);
                                }
                            }
                        }
                        "scoped_identifier" => {
                            if let Some(raw) = self.node_text(func_node) {
                                let dst = rewrite_scoped_call(&raw, current_impl_type);
                                let tail = dst.rsplit("::").next().unwrap_or(&dst);
                                if !dst.is_empty() && !is_noisy_call(&dst) && !is_noisy_call(tail) {
                                    self.push_edge(src, dst, EdgeKind::Calls, line);
                                }
                            }
                        }
                        "field_expression" => {
                            if let Some(field) = func_node.child_by_field_name("field") {
                                if let Some(name) = self.node_text(field) {
                                    if !is_noisy_call(&name) {
                                        self.push_edge(src, name, EdgeKind::Calls, line);
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            "macro_invocation" => {
                if let Some(macro_node) = node.child_by_field_name("macro") {
                    if let Some(macro_name) = self.node_text(macro_node) {
                        let line = node.start_position().row as u32 + 1;
                        let src = enclosing_callable_index.or(parent_symbol_index);
                        if matches!(macro_name.as_str(), "include_str" | "include_bytes" | "include") {
                            let mut cursor = node.walk();
                            for child in node.children(&mut cursor) {
                                if child.kind() == "token_tree" {
                                    if let Some(path) = self.find_first_string_literal(child) {
                                        self.push_edge(src, path, EdgeKind::IncludesFile, line);
                                    }
                                    break;
                                }
                            }
                        } else if macro_name == "concat" {
                            // Tree-sitter keeps nested macro calls inside `concat!(...)` as raw tokens.
                            let mut cursor = node.walk();
                            for child in node.children(&mut cursor) {
                                if child.kind() == "token_tree" {
                                    self.extract_nested_includes(child, src);
                                    break;
                                }
                            }
                        }
                    }
                }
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
                return;
            }
            _ => {}
        }

        let mut cursor = node.walk();
        for child in node.children(&mut cursor) {
            self.walk(child, parent_symbol_index, current_impl_type, enclosing_callable_index);
        }
    }

    fn handle_simple_item(
        &mut self,
        node: Node,
        parent_symbol_index: Option<usize>,
        sym_kind: SymbolKind,
    ) -> Option<usize> {
        let name = node
            .child_by_field_name("name")
            .and_then(|n| self.node_text(n))?;
        if name.is_empty() {
            return None;
        }
        Some(self.push_symbol(node, parent_symbol_index, sym_kind, name.clone(), name))
    }

    fn push_symbol(
        &mut self,
        node: Node,
        parent_index: Option<usize>,
        kind: SymbolKind,
        name: String,
        qualified_name: String,
    ) -> usize {
        let start_line = node.start_position().row as u32 + 1;
        let end_line = node.end_position().row as u32 + 1;
        let signature = extract_signature(node, self.source);
        let doc = extract_doc(node, self.source);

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
        });
        idx
    }

    fn push_edge(&mut self, src_symbol_index: Option<usize>, dst_name: String, kind: EdgeKind, line: u32) {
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

    fn extract_nested_includes(&mut self, tree: Node, src: Option<usize>) {
        let mut cursor = tree.walk();
        let children: Vec<Node> = tree.children(&mut cursor).collect();
        let mut i = 0;
        while i + 2 < children.len() {
            if children[i].kind() == "identifier" && children[i + 1].kind() == "!" && children[i + 2].kind() == "token_tree" {
                if let Some(name) = self.node_text(children[i]) {
                    if matches!(name.as_str(), "include_str" | "include_bytes" | "include") {
                        if let Some(path) = self.find_first_string_literal(children[i + 2]) {
                            let line = children[i].start_position().row as u32 + 1;
                            self.push_edge(src, path, EdgeKind::IncludesFile, line);
                        }
                    }
                }
                i += 3;
                continue;
            }
            i += 1;
        }
    }

    fn find_first_string_literal(&self, node: Node) -> Option<String> {
        match node.kind() {
            "string_literal" | "raw_string_literal" => {
                let raw = self.node_text(node)?;
                return unquote_rust_string(&raw);
            }
            _ => {}
        }

        let mut cursor = node.walk();
        for child in node.children(&mut cursor) {
            if let Some(found) = self.find_first_string_literal(child) {
                return Some(found);
            }
        }
        None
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

fn extract_doc(node: Node, source: &str) -> String {
    let mut lines = Vec::new();
    let mut cur = node.prev_sibling();
    while let Some(sib) = cur {
        match sib.kind() {
            "line_comment" => {
                if let Some(text) = source.get(sib.start_byte()..sib.end_byte()) {
                    let trimmed = text.trim();
                    if let Some(rest) = trimmed.strip_prefix("///").or_else(|| trimmed.strip_prefix("//!")) {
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
        cur = sib.prev_sibling();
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
    let trimmed = raw.trim().trim_start_matches('&').trim();
    let before_generics = trimmed.split('<').next().unwrap_or(trimmed).trim();
    before_generics
        .rsplit("::")
        .next()
        .unwrap_or(before_generics)
        .trim()
        .to_string()
}

fn rewrite_scoped_call(raw: &str, current_impl_type: Option<&str>) -> String {
    let mut segments: Vec<&str> = raw.split("::").map(|s| s.trim()).filter(|s| !s.is_empty()).collect();
    if segments.is_empty() {
        return String::new();
    }

    let first_is_self = segments.first() == Some(&"Self");
    if first_is_self {
        if let Some(ty) = current_impl_type {
            segments[0] = ty;
        }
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
    if let Some(rest) = s.strip_prefix("r") {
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
        assert!(has_self_rewrite, "expected Self:: rewrite to MoteurPeinture::calculer_base");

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
        assert!(has_import, "expected Imports edge for crate::rendu::palette");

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
        assert_eq!(includes, vec!["../shaders/pbr_brdf.wgsl", "../shaders/suspension.wgsl"]);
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
            .find(|s| s.kind == SymbolKind::Method && s.qualified_name == "LanguageExtractor::language")
            .expect("should find LanguageExtractor::language");
        assert!(lang_sig.parent_index.is_some());
        let extract_sig = extracted
            .symbols
            .iter()
            .find(|s| s.kind == SymbolKind::Method && s.qualified_name == "LanguageExtractor::extract")
            .expect("should find LanguageExtractor::extract");
        assert!(extract_sig.parent_index.is_some());
    }
}
