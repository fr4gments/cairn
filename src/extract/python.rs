use std::collections::HashSet;

use anyhow::{Context, Result};
use tree_sitter::{Node, Parser};

use crate::extract::LanguageExtractor;
use crate::model::{EdgeKind, ExtractedEdge, ExtractedFile, ExtractedSymbol, Language, SymbolKind};

pub struct PythonExtractor;

impl LanguageExtractor for PythonExtractor {
    fn language(&self) -> Language {
        Language::Python
    }

    fn extract(&self, source: &str) -> Result<ExtractedFile> {
        let mut parser = Parser::new();
        parser
            .set_language(&tree_sitter_python::LANGUAGE.into())
            .context("failed to load Python tree-sitter grammar")?;

        let tree = parser
            .parse(source, None)
            .context("failed to parse Python source")?;

        let mut collector = PythonCollector {
            source,
            file: ExtractedFile::default(),
            seen_edges: HashSet::new(),
        };
        collector.walk(tree.root_node(), None, None, None, None);
        Ok(collector.file)
    }
}

struct PythonCollector<'a> {
    source: &'a str,
    file: ExtractedFile,
    seen_edges: HashSet<(Option<usize>, EdgeKind, String, u32)>,
}

impl<'a> PythonCollector<'a> {
    fn walk(
        &mut self,
        node: Node,
        parent_symbol_index: Option<usize>,
        current_class: Option<&str>,
        enclosing_callable_index: Option<usize>,
        decorated_node: Option<Node>,
    ) {
        match node.kind() {
            "decorated_definition" => {
                if let Some(def) = node.child_by_field_name("definition") {
                    self.walk(
                        def,
                        parent_symbol_index,
                        current_class,
                        enclosing_callable_index,
                        Some(node),
                    );
                }
                return;
            }
            "class_definition" => {
                if let Some(name_node) = node.child_by_field_name("name")
                    && let Some(name) = self.node_text(name_node)
                {
                    let span_node = decorated_node.unwrap_or(node);
                    let qualified_name = match current_class {
                        Some(outer) => format!("{outer}::{name}"),
                        None => name.clone(),
                    };
                    let doc = extract_docstring_or_comment(node, span_node, self.source);
                    let signature = extract_signature(node, decorated_node, self.source);
                    let idx = self.push_symbol(
                        span_node,
                        parent_symbol_index,
                        SymbolKind::Class,
                        name.clone(),
                        qualified_name,
                        signature,
                        doc,
                    );
                    if let Some(body) = node.child_by_field_name("body") {
                        self.walk(body, Some(idx), Some(name.as_str()), Some(idx), None);
                    }
                }
                return;
            }
            "function_definition" => {
                if let Some(name_node) = node.child_by_field_name("name")
                    && let Some(name) = self.node_text(name_node)
                {
                    let span_node = decorated_node.unwrap_or(node);
                    let (kind, qualified_name) = match current_class {
                        Some(cls) => (SymbolKind::Method, format!("{cls}::{name}")),
                        None => (SymbolKind::Function, name.clone()),
                    };
                    let doc = extract_docstring_or_comment(node, span_node, self.source);
                    let signature = extract_signature(node, decorated_node, self.source);
                    let idx = self.push_symbol(
                        span_node,
                        parent_symbol_index,
                        kind,
                        name,
                        qualified_name,
                        signature,
                        doc,
                    );
                    if let Some(body) = node.child_by_field_name("body") {
                        self.walk(body, Some(idx), current_class, Some(idx), None);
                    }
                }
                return;
            }
            "assignment" if parent_symbol_index.is_none() => {
                if let Some(left) = node.child_by_field_name("left")
                    && left.kind() == "identifier"
                    && let Some(name) = self.node_text(left)
                    && is_constant_name(&name)
                {
                    let doc = extract_leading_comments(node, self.source);
                    let signature = collapse_truncate(self.source.get(node.start_byte()..node.end_byte()).unwrap_or(""), 140);
                    self.push_symbol(
                        node,
                        None,
                        SymbolKind::Const,
                        name.clone(),
                        name,
                        signature,
                        doc,
                    );
                }
            }
            "call" => {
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
                        "attribute" => {
                            if let Some(attr) = func_node.child_by_field_name("attribute")
                                && let Some(attr_name) = self.node_text(attr)
                            {
                                let obj_name = func_node
                                    .child_by_field_name("object")
                                    .and_then(|o| self.node_text(o));
                                let dst = match (obj_name.as_deref(), current_class) {
                                    (Some("self" | "cls"), Some(cls)) => {
                                        format!("{cls}::{attr_name}")
                                    }
                                    _ => attr_name.clone(),
                                };
                                if !is_noisy_call(&attr_name) && !is_noisy_call(&dst) {
                                    self.push_edge(src, dst, EdgeKind::Calls, line);
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            "import_statement" | "import_from_statement" => {
                if let Some(raw) = self.node_text(node) {
                    let cleaned = collapse_truncate(&raw, 120);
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
            self.walk(
                child,
                parent_symbol_index,
                current_class,
                enclosing_callable_index,
                None,
            );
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
    ) -> usize {
        let start_line = node.start_position().row as u32 + 1;
        let end_line = node.end_position().row as u32 + 1;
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

fn extract_signature(def_node: Node, decorated_node: Option<Node>, source: &str) -> String {
    let mut parts = Vec::new();
    if let Some(dec_parent) = decorated_node {
        let mut cursor = dec_parent.walk();
        for child in dec_parent.children(&mut cursor) {
            if child.kind() == "decorator"
                && let Some(raw) = source.get(child.start_byte()..child.end_byte())
            {
                let d = collapse_truncate(raw, 40);
                if !d.is_empty() {
                    parts.push(d);
                }
            }
        }
    }

    let body_start = def_node
        .child_by_field_name("body")
        .map(|b| b.start_byte())
        .unwrap_or(def_node.end_byte());
    let header_slice = source
        .get(def_node.start_byte()..body_start)
        .unwrap_or("")
        .trim_end();
    let header = header_slice.strip_suffix(':').unwrap_or(header_slice);
    parts.push(header.to_string());
    collapse_truncate(&parts.join(" "), 140)
}

fn extract_docstring_or_comment(def_node: Node, span_node: Node, source: &str) -> String {
    if let Some(body) = def_node.child_by_field_name("body") {
        let mut cursor = body.walk();
        for child in body.children(&mut cursor) {
            if child.kind() == "comment" {
                continue;
            }
            if child.kind() == "expression_statement"
                && let Some(str_node) = child.named_child(0)
                && str_node.kind() == "string"
                && let Some(raw) = source.get(str_node.start_byte()..str_node.end_byte())
            {
                let cleaned = unquote_python_string(raw);
                let doc = collapse_truncate(&cleaned, 200);
                if !doc.is_empty() {
                    return doc;
                }
            }
            break;
        }
    }
    extract_leading_comments(span_node, source)
}

fn extract_leading_comments(node: Node, source: &str) -> String {
    let mut lines = Vec::new();
    let mut prev = node.prev_sibling();
    let mut expected_row = node.start_position().row;

    while let Some(sib) = prev {
        if sib.kind() != "comment" {
            break;
        }
        let sib_end_row = sib.end_position().row;
        if expected_row > sib_end_row + 1 {
            break;
        }
        if let Some(text) = source.get(sib.start_byte()..sib.end_byte()) {
            let trimmed = text.trim_start_matches('#').trim();
            if !trimmed.is_empty() {
                lines.push(trimmed.to_string());
            }
        }
        expected_row = sib.start_position().row;
        prev = sib.prev_sibling();
    }

    lines.reverse();
    collapse_truncate(&lines.join(" "), 200)
}

fn unquote_python_string(raw: &str) -> String {
    let mut s = raw.trim();
    // Strip optional prefixes like r, u, b, f
    while let Some(first) = s.chars().next() {
        if matches!(first, 'r' | 'R' | 'u' | 'U' | 'b' | 'B' | 'f' | 'F')
            && s.chars().nth(1).is_some_and(|c| c == '"' || c == '\'' || c.is_ascii_alphabetic())
        {
            s = &s[first.len_utf8()..];
        } else {
            break;
        }
    }
    for delim in ["\"\"\"", "'''", "\"", "'"] {
        if let Some(inner) = s.strip_prefix(delim).and_then(|rest| rest.strip_suffix(delim)) {
            return inner.to_string();
        }
    }
    s.to_string()
}

fn collapse_truncate(input: &str, max_chars: usize) -> String {
    let mut out = String::new();
    let mut prev_ws = false;
    for ch in input.chars() {
        if ch.is_whitespace() {
            if !out.is_empty() && !prev_ws {
                out.push(' ');
            }
            prev_ws = true;
        } else {
            out.push(ch);
            prev_ws = false;
        }
    }
    let trimmed = out.trim();
    if trimmed.chars().count() <= max_chars {
        trimmed.to_string()
    } else {
        trimmed.chars().take(max_chars).collect()
    }
}

fn is_noisy_call(name: &str) -> bool {
    matches!(
        name,
        "print"
            | "len"
            | "range"
            | "str"
            | "int"
            | "float"
            | "bool"
            | "list"
            | "dict"
            | "set"
            | "tuple"
            | "isinstance"
            | "issubclass"
            | "type"
            | "super"
            | "enumerate"
            | "zip"
            | "map"
            | "filter"
            | "any"
            | "all"
            | "min"
            | "max"
            | "sum"
            | "abs"
            | "round"
            | "sorted"
            | "reversed"
            | "open"
            | "getattr"
            | "setattr"
            | "hasattr"
            | "next"
            | "iter"
            | "id"
            | "repr"
            | "format"
            | "append"
            | "extend"
            | "get"
            | "items"
            | "keys"
            | "values"
            | "update"
            | "pop"
            | "join"
            | "split"
            | "strip"
            | "replace"
            | "startswith"
            | "endswith"
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extracts_classes_methods_calls_imports_constants_and_docs() {
        let src = r#"
import math
from dataclasses import dataclass

MAX_STEPS = 128

# Helper comment
def normalize(val: float) -> float:
    """Normalise une valeur positive."""
    return val / max(1.0, abs(val))

@dataclass
class Simulation:
    """Pilote une simulation numérique."""

    def compute(self, x: float) -> float:
        print(x)
        y = normalize(x)
        return self.step(y)

    @staticmethod
    def helper() -> int:
        return 1

    def step(self, y: float) -> float:
        return math.sqrt(y)

    async def run(self) -> float:
        return self.compute(1.0)
"#;
        let extracted = PythonExtractor.extract(src).expect("extract should succeed");

        assert!(extracted.symbols.iter().any(|s| s.kind == SymbolKind::Const && s.name == "MAX_STEPS"));

        let norm = extracted
            .symbols
            .iter()
            .find(|s| s.kind == SymbolKind::Function && s.name == "normalize")
            .expect("should find normalize");
        assert!(norm.doc.contains("Normalise une valeur"));

        let cls = extracted
            .symbols
            .iter()
            .find(|s| s.kind == SymbolKind::Class && s.name == "Simulation")
            .expect("should find Simulation class");
        assert!(cls.signature.contains("@dataclass"));
        assert!(cls.doc.contains("Pilote une simulation"));

        let compute = extracted
            .symbols
            .iter()
            .find(|s| s.kind == SymbolKind::Method && s.qualified_name == "Simulation::compute")
            .expect("should find Simulation::compute");
        assert!(compute.parent_index.is_some());

        let helper = extracted
            .symbols
            .iter()
            .find(|s| s.kind == SymbolKind::Method && s.qualified_name == "Simulation::helper")
            .expect("should find decorated staticmethod");
        assert!(helper.signature.contains("@staticmethod"));

        assert!(extracted
            .symbols
            .iter()
            .any(|s| s.kind == SymbolKind::Method && s.qualified_name == "Simulation::run"));

        assert!(extracted
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::Calls && e.dst_name == "Simulation::step"));
        assert!(extracted
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::Calls && e.dst_name == "normalize"));
        assert!(!extracted
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::Calls && e.dst_name == "print"));
        assert!(extracted
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::Imports && e.dst_name == "from dataclasses import dataclass"));
    }

    #[test]
    fn handles_utf8_docstrings_safely() {
        let long_doc = "é".repeat(250);
        let src = format!("def accentuee():\n    \"\"\"{long_doc}\"\"\"\n    pass\n");
        let extracted = PythonExtractor.extract(&src).expect("extract should succeed");
        let sym = extracted
            .symbols
            .iter()
            .find(|s| s.name == "accentuee")
            .expect("should find fn");
        assert_eq!(sym.doc.chars().count(), 200);
    }
}
