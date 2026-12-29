use std::collections::HashSet;

use anyhow::{Context, Result};
use tree_sitter::{Node, Parser};

use crate::extract::{LanguageExtractor, parse_with_timeout, truncate_name};
use crate::model::{EdgeKind, ExtractedEdge, ExtractedFile, ExtractedSymbol, Language, SymbolKind};

pub struct WgslExtractor;

impl LanguageExtractor for WgslExtractor {
    fn language(&self) -> Language {
        Language::Wgsl
    }

    fn extract(&self, source: &str) -> Result<ExtractedFile> {
        let mut parser = Parser::new();
        parser
            .set_language(&tree_sitter_wgsl_bevy::LANGUAGE.into())
            .context("failed to load tree-sitter WGSL grammar")?;

        let tree = parse_with_timeout(&mut parser, source, "WGSL")?;

        let root = tree.root_node();
        let mut file = ExtractedFile::default();
        let mut binding_names: HashSet<String> = HashSet::new();
        let mut fn_nodes: Vec<(usize, Node)> = Vec::new();

        // Pass 1 (iterative): collect top-level declarations and binding names.
        collect_declarations_iterative(root, source, &mut file, &mut binding_names, &mut fn_nodes);

        // Pass 2 (iterative): walk function bodies to extract Calls and ReadsUniform edges.
        let mut seen_calls: HashSet<(Option<usize>, String, u32)> = HashSet::new();
        let mut seen_uniforms: HashSet<(Option<usize>, String)> = HashSet::new();

        for (sym_idx, fn_node) in fn_nodes {
            if let Some(body) = find_child_by_kind(fn_node, "compound_statement") {
                walk_body_iterative(
                    body,
                    source,
                    sym_idx,
                    &binding_names,
                    &mut file,
                    &mut seen_calls,
                    &mut seen_uniforms,
                );
            }
        }

        Ok(file)
    }
}

const MAX_AST_DEPTH: usize = 256;

fn collect_declarations_iterative<'a>(
    root: Node<'a>,
    source: &str,
    file: &mut ExtractedFile,
    binding_names: &mut HashSet<String>,
    fn_nodes: &mut Vec<(usize, Node<'a>)>,
) {
    let mut stack: Vec<(Node<'a>, usize)> = vec![(root, 0)];

    while let Some((container, depth)) = stack.pop() {
        if depth > MAX_AST_DEPTH {
            continue;
        }
        let mut cursor = container.walk();
        let children: Vec<Node<'a>> = container.children(&mut cursor).collect();

        for (i, &child) in children.iter().enumerate() {
            match child.kind() {
                "function_declaration" => {
                    if let Some(name) = extract_decl_name(child, source, "fn") {
                        let attrs = collect_attributes_from_slice(&children, i, child, source);
                        let is_stage = attrs.iter().any(|a| {
                            a.contains("@vertex")
                                || a.contains("@fragment")
                                || a.contains("@compute")
                        });
                        let kind = if is_stage {
                            SymbolKind::ShaderStage
                        } else {
                            SymbolKind::Function
                        };
                        let signature = extract_signature(child, source, &attrs);
                        let doc = extract_doc_from_slice(&children, i, source);
                        let start_line = child.start_position().row as u32 + 1;
                        let end_line = child.end_position().row as u32 + 1;

                        let idx = file.symbols.len();
                        let name = truncate_name(&name);
                        file.symbols.push(ExtractedSymbol {
                            parent_index: None,
                            kind,
                            name: name.clone(),
                            qualified_name: name,
                            signature,
                            doc,
                            start_line,
                            end_line,
                            is_declaration: false,
                        });
                        fn_nodes.push((idx, child));
                    }
                }
                "struct_declaration" => {
                    if let Some(name) = extract_decl_name(child, source, "struct") {
                        let attrs = collect_attributes_from_slice(&children, i, child, source);
                        let signature = extract_signature(child, source, &attrs);
                        let doc = extract_doc_from_slice(&children, i, source);
                        let name = truncate_name(&name);
                        file.symbols.push(ExtractedSymbol {
                            parent_index: None,
                            kind: SymbolKind::Struct,
                            name: name.clone(),
                            qualified_name: name,
                            signature,
                            doc,
                            start_line: child.start_position().row as u32 + 1,
                            end_line: child.end_position().row as u32 + 1,
                            is_declaration: false,
                        });
                    }
                }
                "global_variable_declaration" => {
                    let attrs = collect_attributes_from_slice(&children, i, child, source);
                    let is_binding = attrs
                        .iter()
                        .any(|a| a.contains("@group") || a.contains("@binding"));
                    if let Some(name) = extract_global_var_name(child, source) {
                        let kind = if is_binding {
                            binding_names.insert(name.clone());
                            SymbolKind::Binding
                        } else {
                            SymbolKind::Static
                        };
                        let signature = extract_signature(child, source, &attrs);
                        let doc = extract_doc_from_slice(&children, i, source);
                        let name = truncate_name(&name);
                        file.symbols.push(ExtractedSymbol {
                            parent_index: None,
                            kind,
                            name: name.clone(),
                            qualified_name: name,
                            signature,
                            doc,
                            start_line: child.start_position().row as u32 + 1,
                            end_line: child.end_position().row as u32 + 1,
                            is_declaration: false,
                        });
                    }
                }
                "global_constant_declaration" | "const_declaration" | "override_declaration" => {
                    if let Some(name) = extract_decl_name(child, source, "const")
                        .or_else(|| extract_decl_name(child, source, "let"))
                        .or_else(|| extract_decl_name(child, source, "override"))
                    {
                        let attrs = collect_attributes_from_slice(&children, i, child, source);
                        let signature = extract_signature(child, source, &attrs);
                        let doc = extract_doc_from_slice(&children, i, source);
                        let name = truncate_name(&name);
                        file.symbols.push(ExtractedSymbol {
                            parent_index: None,
                            kind: SymbolKind::Const,
                            name: name.clone(),
                            qualified_name: name,
                            signature,
                            doc,
                            start_line: child.start_position().row as u32 + 1,
                            end_line: child.end_position().row as u32 + 1,
                            is_declaration: false,
                        });
                    }
                }
                "type_alias_declaration" => {
                    if let Some(name) = extract_decl_name(child, source, "alias")
                        .or_else(|| extract_decl_name(child, source, "type"))
                    {
                        let attrs = collect_attributes_from_slice(&children, i, child, source);
                        let signature = extract_signature(child, source, &attrs);
                        let doc = extract_doc_from_slice(&children, i, source);
                        let name = truncate_name(&name);
                        file.symbols.push(ExtractedSymbol {
                            parent_index: None,
                            kind: SymbolKind::TypeAlias,
                            name: name.clone(),
                            qualified_name: name,
                            signature,
                            doc,
                            start_line: child.start_position().row as u32 + 1,
                            end_line: child.end_position().row as u32 + 1,
                            is_declaration: false,
                        });
                    }
                }
                "global_decl" | "translation_unit" => {
                    if depth < MAX_AST_DEPTH {
                        stack.push((child, depth + 1));
                    }
                }
                _ => {}
            }
        }
    }
}

fn walk_body_iterative(
    root: Node,
    source: &str,
    src_sym_idx: usize,
    binding_names: &HashSet<String>,
    file: &mut ExtractedFile,
    seen_calls: &mut HashSet<(Option<usize>, String, u32)>,
    seen_uniforms: &mut HashSet<(Option<usize>, String)>,
) {
    let mut stack = vec![(root, 0usize)];
    while let Some((node, depth)) = stack.pop() {
        if depth > MAX_AST_DEPTH {
            continue;
        }
        let kind = node.kind();

        if kind == "type_constructor_or_function_call_expression"
            || kind == "function_call_statement"
            || kind == "call_expression"
        {
            if let Some(callee) = extract_callee_name(node, source)
                && !callee.is_empty()
                && !is_wgsl_builtin(&callee)
            {
                let line = node.start_position().row as u32 + 1;
                let key = (Some(src_sym_idx), callee.clone(), line);
                if seen_calls.insert(key) {
                    file.edges.push(ExtractedEdge {
                        src_symbol_index: Some(src_sym_idx),
                        dst_name: callee,
                        kind: EdgeKind::Calls,
                        line,
                        receiver: None,
                    });
                }
            }
        } else if kind == "identifier"
            && let Some(text) = node_text(node, source)
            && binding_names.contains(&text)
        {
            let key = (Some(src_sym_idx), text.clone());
            if seen_uniforms.insert(key) {
                file.edges.push(ExtractedEdge {
                    src_symbol_index: Some(src_sym_idx),
                    dst_name: text,
                    kind: EdgeKind::ReadsUniform,
                    line: node.start_position().row as u32 + 1,
                    receiver: None,
                });
            }
        }

        if depth < MAX_AST_DEPTH {
            let mut cursor = node.walk();
            let children: Vec<Node> = node.children(&mut cursor).collect();
            for child in children.into_iter().rev() {
                stack.push((child, depth + 1));
            }
        }
    }
}

fn extract_callee_name(node: Node, source: &str) -> Option<String> {
    if let Some(raw) = node_text(node, source) {
        let before_paren = raw.split('(').next()?.trim();
        let before_generics = before_paren.split('<').next()?.trim();
        let ident = before_generics
            .split_whitespace()
            .last()
            .unwrap_or(before_generics)
            .trim();
        if !ident.is_empty() && ident.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
            return Some(ident.to_string());
        }
    }
    None
}

fn extract_decl_name(node: Node, source: &str, keyword: &str) -> Option<String> {
    if let Some(n) = node.child_by_field_name("name")
        && let Some(t) = node_text(n, source)
    {
        let trimmed = t.trim();
        if !trimmed.is_empty() {
            return Some(trimmed.to_string());
        }
    }

    let mut seen_kw = false;
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        let text = node_text(child, source).unwrap_or_default();
        if child.kind() == keyword || text == keyword {
            seen_kw = true;
            continue;
        }
        if seen_kw && child.kind() == "identifier" {
            let trimmed = text.trim();
            if !trimmed.is_empty() {
                return Some(trimmed.to_string());
            }
        }
    }

    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        if child.kind() == "identifier"
            && let Some(t) = node_text(child, source)
        {
            let trimmed = t.trim();
            if !trimmed.is_empty() {
                return Some(trimmed.to_string());
            }
        }
    }

    None
}

fn extract_global_var_name(node: Node, source: &str) -> Option<String> {
    if let Some(var_decl) = find_child_by_kind(node, "variable_declaration")
        && let Some(name) = extract_var_ident(var_decl, source)
    {
        return Some(name);
    }
    extract_var_ident(node, source)
}

fn extract_var_ident(node: Node, source: &str) -> Option<String> {
    if let Some(n) = node.child_by_field_name("name")
        && let Some(t) = node_text(n, source)
    {
        let trimmed = t.trim();
        if !trimmed.is_empty() {
            return Some(trimmed.to_string());
        }
    }
    if let Some(ident_decl) = find_child_by_kind(node, "variable_identifier_declaration")
        && let Some(id) = find_child_by_kind(ident_decl, "identifier")
    {
        return node_text(id, source).map(|s| s.trim().to_string());
    }
    if let Some(id) = find_child_by_kind(node, "identifier") {
        return node_text(id, source).map(|s| s.trim().to_string());
    }
    None
}

fn collect_attributes_from_slice(
    siblings: &[Node],
    idx: usize,
    node: Node,
    source: &str,
) -> Vec<String> {
    let mut prev_attrs = Vec::new();
    let mut j = idx;
    while j > 0 {
        j -= 1;
        let sib = siblings[j];
        if sib.kind() == "attribute" {
            if let Some(text) = node_text(sib, source) {
                prev_attrs.push(collapse_ws(&text));
            }
        } else {
            break;
        }
    }
    prev_attrs.reverse();

    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        if child.kind() == "attribute"
            && let Some(text) = node_text(child, source)
        {
            prev_attrs.push(collapse_ws(&text));
        }
    }
    prev_attrs
}

fn find_child_by_kind<'a>(node: Node<'a>, kind: &str) -> Option<Node<'a>> {
    let mut cursor = node.walk();
    node.children(&mut cursor).find(|c| c.kind() == kind)
}

fn extract_signature(node: Node, source: &str, attrs: &[String]) -> String {
    let start = node.start_byte();
    let end = node.end_byte().min(source.len());
    let raw = source.get(start..end).unwrap_or("");
    let cut = raw
        .find('{')
        .into_iter()
        .chain(raw.find(';'))
        .min()
        .or_else(|| raw.find('\n'))
        .unwrap_or(raw.len());

    let base = collapse_ws(&raw[..cut]);
    let combined = if attrs.is_empty() {
        base
    } else {
        let missing: Vec<&str> = attrs
            .iter()
            .map(|a| a.as_str())
            .filter(|a| !base.contains(a))
            .collect();
        if missing.is_empty() {
            base
        } else {
            format!("{} {}", missing.join(" "), base)
        }
    };
    truncate_chars(&combined, 140)
}

/// O(1)-indexed backward sibling scan over the already-collected `children` slice
/// (avoids tree-sitter's O(depth) `prev_sibling()`).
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
        match sib.kind() {
            "line_comment" | "comment" => {
                if let Some(text) = node_text(sib, source) {
                    let trimmed = text.trim();
                    if let Some(rest) = trimmed.strip_prefix("//") {
                        lines.push(rest.trim().to_string());
                    } else {
                        break;
                    }
                } else {
                    break;
                }
            }
            "attribute" => {
                // Skip attributes sitting between comments and declaration.
            }
            _ => break,
        }
        expected_row = sib.start_position().row;
    }
    lines.reverse();
    let joined = lines
        .into_iter()
        .filter(|l| !l.is_empty())
        .collect::<Vec<_>>()
        .join(" ");
    truncate_chars(&joined, 200)
}

fn node_text(node: Node, source: &str) -> Option<String> {
    source
        .get(node.start_byte()..node.end_byte())
        .map(|s| s.to_string())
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

fn is_wgsl_builtin(name: &str) -> bool {
    matches!(
        name,
        "vec2"
            | "vec3"
            | "vec4"
            | "vec2f"
            | "vec3f"
            | "vec4f"
            | "vec2u"
            | "vec3u"
            | "vec4u"
            | "vec2i"
            | "vec3i"
            | "vec4i"
            | "vec2h"
            | "vec3h"
            | "vec4h"
            | "mat2x2"
            | "mat3x3"
            | "mat4x4"
            | "mat2x2f"
            | "mat3x3f"
            | "mat4x4f"
            | "f32"
            | "f16"
            | "u32"
            | "i32"
            | "bool"
            | "array"
            | "ptr"
            | "atomic"
            | "mix"
            | "clamp"
            | "smoothstep"
            | "step"
            | "dot"
            | "cross"
            | "length"
            | "distance"
            | "normalize"
            | "reflect"
            | "refract"
            | "max"
            | "min"
            | "abs"
            | "sign"
            | "floor"
            | "ceil"
            | "round"
            | "fract"
            | "trunc"
            | "sqrt"
            | "inverseSqrt"
            | "pow"
            | "exp"
            | "exp2"
            | "log"
            | "log2"
            | "sin"
            | "cos"
            | "tan"
            | "asin"
            | "acos"
            | "atan"
            | "atan2"
            | "sinh"
            | "cosh"
            | "tanh"
            | "select"
            | "saturate"
            | "fma"
            | "fwidth"
            | "fwidthFine"
            | "fwidthCoarse"
            | "dpdx"
            | "dpdy"
            | "dpdxFine"
            | "dpdyFine"
            | "dpdxCoarse"
            | "dpdyCoarse"
            | "any"
            | "all"
            | "degrees"
            | "radians"
            | "transpose"
            | "determinant"
            | "pack2x16float"
            | "unpack2x16float"
            | "bitcast"
            | "textureSample"
            | "textureSampleLevel"
            | "textureSampleCompare"
            | "textureSampleCompareLevel"
            | "textureSampleBias"
            | "textureSampleGrad"
            | "textureLoad"
            | "textureStore"
            | "textureDimensions"
            | "textureNumLevels"
            | "atomicAdd"
            | "atomicSub"
            | "atomicMax"
            | "atomicMin"
            | "atomicAnd"
            | "atomicOr"
            | "atomicXor"
            | "atomicLoad"
            | "atomicStore"
            | "atomicExchange"
            | "atomicCompareExchangeWeak"
            | "workgroupBarrier"
            | "storageBarrier"
            | "textureBarrier"
            | "arrayLength"
            | "countOneBits"
            | "reverseBits"
            | "firstLeadingBit"
            | "firstTrailingBit"
            | "extractBits"
            | "insertBits"
            | "frexp"
            | "ldexp"
            | "modf"
            | "quantizeToF16"
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extracts_wgsl_symbols_calls_and_uniform_reads() {
        let src = r#"
// Paramètres généraux de la frame
struct FrameUniforms {
    temps: f32,
    resolution: vec2f,
}

@group(0) @binding(0)
var<uniform> u_frame: FrameUniforms;

@group(0) @binding(1)
var t_albedo: texture_2d<f32>;

const PI: f32 = 3.14159265;

// Calcule l'éclairage peint principal.
fn painted_incidence(uv: vec2f) -> f32 {
    let base = clamp(uv.x, 0.0, 1.0);
    return base * sin(u_frame.temps);
}

// Point d'entrée fragment
@fragment
fn fs_main(@location(0) uv: vec2f) -> @location(0) vec4f {
    let k = painted_incidence(uv);
    let col = vec3f(k, k, k);
    let _t = textureDimensions(t_albedo);
    let _u = u_frame.resolution;
    return vec4f(col, 1.0);
}
"#;

        let extracted = WgslExtractor.extract(src).expect("extract should succeed");

        let struct_sym = extracted
            .symbols
            .iter()
            .find(|s| s.kind == SymbolKind::Struct && s.name == "FrameUniforms")
            .expect("should find FrameUniforms struct");
        assert!(struct_sym.doc.contains("Paramètres généraux"));

        let binding_sym = extracted
            .symbols
            .iter()
            .find(|s| s.kind == SymbolKind::Binding && s.name == "u_frame")
            .expect("should find u_frame binding");
        assert!(binding_sym.signature.contains("@group(0)"));
        assert!(binding_sym.signature.contains("@binding(0)"));

        let fs_sym = extracted
            .symbols
            .iter()
            .find(|s| s.kind == SymbolKind::ShaderStage && s.name == "fs_main")
            .expect("should find fs_main shader stage");
        assert!(fs_sym.signature.contains("@fragment"));
        assert!(fs_sym.doc.contains("Point d'entrée fragment"));

        let helper_sym = extracted
            .symbols
            .iter()
            .find(|s| s.kind == SymbolKind::Function && s.name == "painted_incidence")
            .expect("should find painted_incidence fn");
        assert!(helper_sym.doc.contains("éclairage peint"));

        let has_call = extracted
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::Calls && e.dst_name == "painted_incidence");
        assert!(has_call, "expected call edge to painted_incidence");

        let has_builtin = extracted.edges.iter().any(|e| {
            e.kind == EdgeKind::Calls
                && (e.dst_name == "vec3f"
                    || e.dst_name == "vec4f"
                    || e.dst_name == "clamp"
                    || e.dst_name == "sin"
                    || e.dst_name == "textureDimensions")
        });
        assert!(!has_builtin, "builtins should be filtered out");

        let has_u_frame_read = extracted
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::ReadsUniform && e.dst_name == "u_frame");
        assert!(has_u_frame_read, "expected ReadsUniform edge for u_frame");

        let has_tex_read = extracted
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::ReadsUniform && e.dst_name == "t_albedo");
        assert!(has_tex_read, "expected ReadsUniform edge for t_albedo");
    }

    #[test]
    fn skips_detached_file_header_comment() {
        let src = r#"
// En-tête de fichier séparé par une ligne vide

struct Light {
    dir: vec3f,
}
"#;
        let extracted = WgslExtractor.extract(src).expect("extract should succeed");
        let light = extracted
            .symbols
            .iter()
            .find(|s| s.name == "Light")
            .expect("should find Light");
        assert!(
            light.doc.is_empty(),
            "detached header comment should not attach: {}",
            light.doc
        );
    }

    #[test]
    fn handles_deeply_nested_expression_without_stack_overflow() {
        let depth = 8_000;
        let mut src = String::with_capacity(depth * 2 + 64);
        src.push_str("fn deep() -> f32 { return ");
        for _ in 0..depth {
            src.push('(');
        }
        src.push_str("1.0");
        for _ in 0..depth {
            src.push(')');
        }
        src.push_str("; }\n");

        let extracted = WgslExtractor.extract(&src).expect("extract should succeed");
        assert!(extracted.symbols.iter().any(|s| s.name == "deep"));
    }
}
