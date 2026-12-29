use std::collections::HashSet;
use std::rc::Rc;

use anyhow::{Context, Result};
use tree_sitter::{Node, Parser};

use crate::extract::python_scope::Scopes;
use crate::extract::{LanguageExtractor, parse_with_timeout, truncate_name};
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

        let tree = parse_with_timeout(&mut parser, source, "Python")?;

        let mut collector = PythonCollector {
            source,
            scopes: Scopes::collect(tree.root_node(), source),
            file: ExtractedFile::default(),
            seen_edges: HashSet::new(),
        };
        collector.walk_iterative(tree.root_node());
        Ok(collector.file)
    }
}

pub(super) const MAX_AST_DEPTH: usize = 256;

struct WalkFrame<'tree> {
    node: Node<'tree>,
    parent_symbol_index: Option<usize>,
    current_class: Option<Rc<str>>,
    enclosing_callable_index: Option<usize>,
    decorated_node: Option<Node<'tree>>,
    /// Index into `PythonCollector::scopes` of the enclosing function (0 for the module).
    scope: usize,
    depth: usize,
    leading_doc: String,
}

/// Caller, kind, callee, line and receiver.
type EdgeKey = (Option<usize>, EdgeKind, String, u32, Option<String>);

struct PythonCollector<'a> {
    source: &'a str,
    scopes: Scopes,
    file: ExtractedFile,
    seen_edges: HashSet<EdgeKey>,
}

impl<'a> PythonCollector<'a> {
    /// Iterative AST traversal backed by an explicit heap stack with a strict depth cap
    /// and O(1) slice-based comment lookup (avoiding O(depth) `prev_sibling()` calls).
    fn walk_iterative<'tree>(&mut self, root: Node<'tree>) {
        let mut stack = vec![WalkFrame {
            node: root,
            parent_symbol_index: None,
            current_class: None,
            enclosing_callable_index: None,
            decorated_node: None,
            scope: 0,
            depth: 0,
            leading_doc: String::new(),
        }];

        while let Some(frame) = stack.pop() {
            let node = frame.node;
            let parent_symbol_index = frame.parent_symbol_index;
            let current_class = frame.current_class;
            let enclosing_callable_index = frame.enclosing_callable_index;
            let decorated_node = frame.decorated_node;
            let scope = frame.scope;
            let depth = frame.depth;
            let leading_doc = frame.leading_doc;

            if depth > MAX_AST_DEPTH {
                continue;
            }

            match node.kind() {
                "decorated_definition" => {
                    if depth < MAX_AST_DEPTH
                        && let Some(def) = node.child_by_field_name("definition")
                    {
                        stack.push(WalkFrame {
                            node: def,
                            parent_symbol_index,
                            current_class,
                            enclosing_callable_index,
                            decorated_node: Some(node),
                            scope,
                            depth: depth + 1,
                            leading_doc,
                        });
                    }
                    continue;
                }
                "class_definition" => {
                    if let Some(name_node) = node.child_by_field_name("name")
                        && let Some(name) = self.node_text(name_node)
                    {
                        let span_node = decorated_node.unwrap_or(node);
                        let qualified_name = match current_class.as_deref() {
                            Some(outer) => format!("{outer}::{name}"),
                            None => name.clone(),
                        };
                        let doc = extract_docstring(node, self.source)
                            .unwrap_or(leading_doc);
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
                        if depth < MAX_AST_DEPTH
                            && let Some(body) = node.child_by_field_name("body")
                        {
                            stack.push(WalkFrame {
                                node: body,
                                parent_symbol_index: Some(idx),
                                current_class: Some(Rc::from(truncate_name(&name))),
                                enclosing_callable_index: None,
                                decorated_node: None,
                                scope,
                                depth: depth + 1,
                                leading_doc: String::new(),
                            });
                        }
                    }
                    continue;
                }
                "function_definition" => {
                    if let Some(name_node) = node.child_by_field_name("name")
                        && let Some(name) = self.node_text(name_node)
                    {
                        let span_node = decorated_node.unwrap_or(node);
                        // A nested `def` inside a method body is a local function,
                        // not a method on the enclosing class.
                        let is_method =
                            enclosing_callable_index.is_none() && current_class.is_some();
                        let (kind, qualified_name) = if is_method {
                            (
                                SymbolKind::Method,
                                format!("{}::{name}", current_class.as_deref().unwrap()),
                            )
                        } else {
                            (SymbolKind::Function, name.clone())
                        };
                        let doc = extract_docstring(node, self.source)
                            .unwrap_or(leading_doc);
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
                        if depth < MAX_AST_DEPTH
                            && let Some(body) = node.child_by_field_name("body")
                        {
                            stack.push(WalkFrame {
                                node: body,
                                parent_symbol_index: Some(idx),
                                current_class,
                                enclosing_callable_index: Some(idx),
                                decorated_node: None,
                                scope: self.scopes.of_function(node, scope),
                                depth: depth + 1,
                                leading_doc: String::new(),
                            });
                        }
                    }
                    continue;
                }
                "assignment" if parent_symbol_index.is_none() => {
                    if let Some(left) = node.child_by_field_name("left")
                        && left.kind() == "identifier"
                        && let Some(name) = self.node_text(left)
                        && is_constant_name(&name)
                    {
                        let signature = collapse_truncate(
                            self.source.get(node.start_byte()..node.end_byte()).unwrap_or(""),
                            140,
                        );
                        self.push_symbol(
                            node,
                            None,
                            SymbolKind::Const,
                            name.clone(),
                            name,
                            signature,
                            leading_doc,
                        );
                    }
                }
                "call" => {
                    if let Some(func_node) = node.child_by_field_name("function") {
                        let line = node.start_position().row as u32 + 1;
                        let src = enclosing_callable_index.or(parent_symbol_index);
                        let in_class_body =
                            enclosing_callable_index.is_none() && current_class.is_some();

                        match func_node.kind() {
                            "identifier" => {
                                if let Some(name) = self.node_text(func_node)
                                    && !is_noisy_call(&name)
                                {
                                    let (dst, receiver) =
                                        self.scopes.bare_call(scope, &name, in_class_body);
                                    self.push_edge(src, dst, EdgeKind::Calls, line, receiver);
                                }
                            }
                            "attribute" => {
                                if let Some(attr) = func_node.child_by_field_name("attribute")
                                    && let Some(attr_name) = self.node_text(attr)
                                {
                                    let obj = func_node.child_by_field_name("object");
                                    let obj_name = obj.and_then(|o| self.node_text(o));
                                    let (dst, receiver) =
                                        match (obj_name.as_deref(), current_class.as_deref()) {
                                            (Some("self" | "cls"), Some(cls)) => {
                                                (format!("{cls}::{attr_name}"), None)
                                            }
                                            _ => (
                                                attr_name.clone(),
                                                obj.map(|o| {
                                                    self.scopes.receiver(
                                                        scope,
                                                        o,
                                                        self.source,
                                                        in_class_body,
                                                    )
                                                }),
                                            ),
                                        };
                                    if !is_noisy_call(&attr_name) && !is_noisy_call(&dst) {
                                        self.push_edge(src, dst, EdgeKind::Calls, line, receiver);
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
                            self.push_edge(src, cleaned, EdgeKind::Imports, line, None);
                        }
                    }
                    continue;
                }
                _ => {}
            }

            if depth >= MAX_AST_DEPTH {
                continue;
            }
            let mut cursor = node.walk();
            let children: Vec<Node> = node.children(&mut cursor).collect();
            for i in (0..children.len()).rev() {
                let child = children[i];
                let child_doc = if matches!(
                    child.kind(),
                    "class_definition" | "function_definition" | "decorated_definition" | "assignment"
                ) {
                    extract_leading_comments_from_slice(&children, i, self.source)
                } else {
                    String::new()
                };
                stack.push(WalkFrame {
                    node: child,
                    parent_symbol_index,
                    current_class: current_class.clone(),
                    enclosing_callable_index,
                    decorated_node: None,
                    scope,
                    depth: depth + 1,
                    leading_doc: child_doc,
                });
            }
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
            is_declaration: false,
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

pub(super) fn is_constant_name(name: &str) -> bool {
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

fn extract_docstring(def_node: Node, source: &str) -> Option<String> {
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
                    return Some(doc);
                }
            }
            break;
        }
    }
    None
}

/// O(1)-indexed backward sibling scan over the already-collected `children` slice
/// (avoids tree-sitter's O(depth) `prev_sibling()`).
fn extract_leading_comments_from_slice(children: &[Node], idx: usize, source: &str) -> String {
    let mut lines = Vec::new();
    let mut expected_row = children[idx].start_position().row;
    let mut j = idx;

    while j > 0 {
        j -= 1;
        let sib = children[j];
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
    }

    lines.reverse();
    collapse_truncate(&lines.join(" "), 200)
}

fn unquote_python_string(raw: &str) -> String {
    let mut s = raw.trim();
    while let Some(first) = s.chars().next() {
        if matches!(first, 'r' | 'R' | 'u' | 'U' | 'b' | 'B' | 'f' | 'F')
            && s.chars()
                .nth(1)
                .is_some_and(|c| c == '"' || c == '\'' || c.is_ascii_alphabetic())
        {
            s = &s[first.len_utf8()..];
        } else {
            break;
        }
    }
    for delim in ["\"\"\"", "'''", "\"", "'"] {
        if let Some(inner) = s
            .strip_prefix(delim)
            .and_then(|rest| rest.strip_suffix(delim))
        {
            return inner.to_string();
        }
    }
    s.to_string()
}

fn collapse_truncate(input: &str, max_chars: usize) -> String {
    if max_chars == 0 {
        return String::new();
    }
    let mut out = String::new();
    let mut prev_ws = false;
    let mut count = 0usize;
    for ch in input.chars() {
        if ch.is_whitespace() {
            if !out.is_empty() && !prev_ws {
                prev_ws = true;
            }
        } else {
            if prev_ws {
                if count + 1 >= max_chars {
                    break;
                }
                out.push(' ');
                count += 1;
                prev_ws = false;
            }
            if count >= max_chars {
                break;
            }
            out.push(ch);
            count += 1;
        }
    }
    out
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
        def inner_helper(v: float) -> float:
            return v * 2.0
        print(x)
        y = normalize(inner_helper(x))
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

        assert!(
            extracted
                .symbols
                .iter()
                .any(|s| s.kind == SymbolKind::Const && s.name == "MAX_STEPS")
        );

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

        let inner = extracted
            .symbols
            .iter()
            .find(|s| s.name == "inner_helper")
            .expect("should find inner_helper");
        assert_eq!(inner.kind, SymbolKind::Function);
        assert_eq!(inner.qualified_name, "inner_helper");

        let helper = extracted
            .symbols
            .iter()
            .find(|s| s.kind == SymbolKind::Method && s.qualified_name == "Simulation::helper")
            .expect("should find decorated staticmethod");
        assert!(helper.signature.contains("@staticmethod"));

        assert!(
            extracted
                .symbols
                .iter()
                .any(|s| s.kind == SymbolKind::Method && s.qualified_name == "Simulation::run")
        );

        assert!(
            extracted
                .edges
                .iter()
                .any(|e| e.kind == EdgeKind::Calls && e.dst_name == "Simulation::step")
        );
        assert!(
            extracted
                .edges
                .iter()
                .any(|e| e.kind == EdgeKind::Calls && e.dst_name == "normalize")
        );
        assert!(
            !extracted
                .edges
                .iter()
                .any(|e| e.kind == EdgeKind::Calls && e.dst_name == "print")
        );
        assert!(extracted.edges.iter().any(|e| {
            e.kind == EdgeKind::Imports && e.dst_name == "from dataclasses import dataclass"
        }));
    }

    /// `(line, callee, receiver)` of every call, in source order.
    fn calls(src: &str) -> Vec<(u32, String, Option<String>)> {
        let extracted = PythonExtractor.extract(src).expect("extract should succeed");
        extracted
            .edges
            .into_iter()
            .filter(|e| e.kind == EdgeKind::Calls)
            .map(|e| (e.line, e.dst_name, e.receiver))
            .collect()
    }

    #[test]
    fn calls_remember_the_import_or_object_they_are_made_on() {
        let src = r#"
import os.path, numpy as np
from pkg.motion import Motion, loads as read
from . import motion
class Local:
    def at(self): pass
    def go(self, other):
        self.at()
        other.at()
        self.child.at()
        np.add.at()
        os.path.exists()
        Motion.at()
        read()
        motion.loads()
        Local.at()
        np.zeros(3).at()
        plain()
"#;
        let expected = [
            (8, "Local::at", None),
            (9, "at", Some("?")),
            (10, "at", Some("?")),
            (11, "at", Some("numpy.add")),
            (12, "exists", Some("os.path")),
            (13, "at", Some("pkg.motion.Motion")),
            (14, "loads", Some("pkg.motion")),
            (15, "loads", Some(".motion")),
            (16, "at", Some("@Local")),
            (17, "at", Some("?")),
            (17, "zeros", Some("numpy")),
            (18, "plain", Some("builtins")),
        ];
        let got = calls(src);
        let got: Vec<_> = got.iter().map(|(l, d, r)| (*l, d.as_str(), r.as_deref())).collect();
        assert_eq!(got, expected);
    }

    #[test]
    fn calls_follow_python_scopes_when_reading_imports() {
        let receiver = |src: &str| calls(src).pop().expect("one call").2;
        let is = |src: &str, expected: &str| assert_eq!(receiver(src).as_deref(), Some(expected), "{src}");

        // A parameter or local variable hides the import, but only in its own function.
        is("import motion\ndef f(motion):\n    motion.at()\n", "?");
        is("import motion\ndef f(motion: X = 1):\n    motion.at()\n", "?");
        is("import motion\ndef f():\n    motion = g\n    motion.at()\n", "?");
        is("import motion\ndef f():\n    for i, motion in g:\n        motion.at()\n", "?");
        is("import motion\ndef f():\n    with g as motion:\n        motion.at()\n", "?");
        is("import motion\ndef f(motion): pass\ndef g():\n    motion.at()\n", "motion");
        // Names of a class body are not visible from its methods.
        is("import motion\nclass A:\n    motion = 1\n    def f(self):\n        motion.at()\n", "motion");
        // Imports made inside a function, for itself or for everyone.
        is("def f():\n    import numpy as np\n    np.add.at()\n", "numpy.add");
        is("def f():\n    import numpy as np\ndef g():\n    np.add.at()\n", "builtins.np.add");
        is("np = None\ndef f():\n    global np\n    import numpy as np\ndef g():\n    np.add.at()\n", "numpy.add");
        // Optional dependencies.
        is("try:\n    import numpy as np\nexcept ImportError:\n    np = None\nnp.add.at()\n", "numpy.add");
        is("try:\n    import ujson as j\nexcept ImportError:\n    import json as j\nj.loads()\n", "ujson|json");
        is("try:\n    from a import f\nexcept ImportError:\n    from b import f\nf()\n", "a|b");
        // A bare call to a parameter or variable can reach anything.
        is("def f(at):\n    at()\n", "?");
        is("def f(g):\n    for at in g:\n        at()\n", "?");
        is("def f(g):\n    match g:\n        case [at, 1]:\n            at()\n", "?");
        is("def f():\n    global at\n    at = 1\ndef g():\n    at()\n", "?");
        // A name defined nowhere is provided by Python, or by `import *`.
        is("def f():\n    compile()\n", "builtins");
        is("def f():\n    object.__new__()\n", "builtins.object");
        is("from numpy import *\ndef f():\n    at()\n", "numpy");
        is("from .a import *\nfrom b import *\ndef f():\n    at()\n", ".a|b");
        // Functions, classes and constants of the file, and names of a class body, are linked by
        // name.
        for by_name in [
            "def at(): pass\ndef f():\n    at()\n",
            "class At: pass\ndef f():\n    At()\n",
            "HANDLER = g\ndef f():\n    HANDLER()\n",
            "class A:\n    def at(): pass\n    x = at()\n",
        ] {
            assert_eq!(receiver(by_name), None, "{by_name}");
        }
        // A local fallback keeps its link by name.
        let compat = "try:\n    from math import cbrt\nexcept ImportError:\n    def cbrt(): pass\ncbrt()\n";
        assert_eq!(receiver(compat), None);
    }

    #[test]
    fn huge_import_paths_and_receivers_stay_small() {
        let path = vec!["a"; 20_000].join(".");
        let mut src = format!("import {path} as p\nimport q\n");
        for _ in 0..2_000 {
            src.push_str("p.at()\n");
        }
        src.push_str(&format!("q.{path}.at()\n"));
        let got = calls(&src);
        assert_eq!(got.len(), 2_001);
        assert!(got.iter().all(|(_, _, r)| r.as_deref() == Some("?")), "{:?}", got.last());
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

    #[test]
    fn handles_deeply_chained_addition_without_stack_overflow() {
        let mut src = String::from("def big_sum():\n    return 1");
        for _ in 0..15_000 {
            src.push_str(" + 1");
        }
        src.push('\n');
        let extracted = PythonExtractor.extract(&src).expect("extract should succeed");
        assert!(extracted.symbols.iter().any(|s| s.name == "big_sum"));
    }

    #[test]
    fn chained_assignments_finish_quickly_without_quadratic_dos() {
        let mut src = String::new();
        for _ in 0..5_000 {
            src.push_str("A=");
        }
        src.push_str("1\n");
        let start = std::time::Instant::now();
        let _extracted = PythonExtractor.extract(&src).expect("extract should succeed");
        assert!(start.elapsed() < std::time::Duration::from_secs(2));
    }

    #[test]
    fn extracts_module_constants_inside_try_if_and_chained_assignments() {
        let src = r#"
try:
    import numpy
    HAS_NUMPY = True
except ImportError:
    HAS_NUMPY = False

if True:
    DEFAULT_PATH = "/tmp"

MAX = LIMIT = 10
"#;
        let extracted = PythonExtractor.extract(src).expect("extract should succeed");
        let consts: Vec<&str> = extracted
            .symbols
            .iter()
            .filter(|s| s.kind == SymbolKind::Const)
            .map(|s| s.name.as_str())
            .collect();
        assert!(consts.contains(&"HAS_NUMPY"), "missing HAS_NUMPY in {consts:?}");
        assert!(consts.contains(&"DEFAULT_PATH"), "missing DEFAULT_PATH in {consts:?}");
        assert!(consts.contains(&"MAX"), "missing MAX in {consts:?}");
        assert!(consts.contains(&"LIMIT"), "missing LIMIT in {consts:?}");
    }

    #[test]
    fn long_class_name_with_wide_list_does_not_explode_memory() {
        let huge_cls = format!("C{}", "B".repeat(50_000));
        let items = (0..10_000).map(|_| "0").collect::<Vec<_>>().join(",");
        let src = format!("class {huge_cls}:\n    data = [{items}]\n");
        let extracted = PythonExtractor.extract(&src).expect("extract should succeed");
        assert_eq!(extracted.symbols.len(), 1);
        assert!(extracted.symbols[0].name.chars().count() <= crate::extract::MAX_NAME_CHARS);
        assert!(
            extracted.symbols[0].qualified_name.chars().count() <= crate::extract::MAX_NAME_CHARS
        );
    }
}
