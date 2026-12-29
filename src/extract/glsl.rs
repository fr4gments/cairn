use std::collections::{HashMap, HashSet};

use anyhow::{Context, Result};
use tree_sitter::{Node, Parser};

use crate::extract::{LanguageExtractor, parse_with_timeout, truncate_name};
use crate::model::{EdgeKind, ExtractedEdge, ExtractedFile, ExtractedSymbol, Language, SymbolKind};

pub struct GlslExtractor;

impl LanguageExtractor for GlslExtractor {
    fn language(&self) -> Language {
        Language::Glsl
    }

    fn extract(&self, source: &str) -> Result<ExtractedFile> {
        let mut parser = Parser::new();
        parser
            .set_language(&tree_sitter_glsl::LANGUAGE_GLSL.into())
            .context("failed to load tree-sitter GLSL grammar")?;

        let tree = parse_with_timeout(&mut parser, &mask_precision(source), "GLSL")?;
        let root = tree.root_node();

        let mut file = ExtractedFile::default();
        let mut binding_names: HashSet<String> = HashSet::new();
        let mut field_to_block: HashMap<String, String> = HashMap::new();
        let mut fn_nodes: Vec<(usize, Node)> = Vec::new();
        let mut seen_includes: HashSet<(String, u32)> = HashSet::new();

        // Pass 1 (iterative): collect declarations, interface blocks, macros, and #include edges.
        collect_declarations_iterative(
            root,
            source,
            &mut file,
            &mut binding_names,
            &mut field_to_block,
            &mut fn_nodes,
            &mut seen_includes,
        );

        // Pass 2 (iterative): walk function bodies for Calls and ReadsUniform edges.
        // Old GLSL versions lack `inverse`, `round`, etc.: a shader may define its own.
        let own_functions: HashSet<String> = file
            .symbols
            .iter()
            .filter(|s| s.kind == SymbolKind::Function)
            .map(|s| s.name.clone())
            .collect();
        let mut seen_calls: HashSet<(Option<usize>, String, u32)> = HashSet::new();
        let mut seen_uniforms: HashSet<(Option<usize>, String)> = HashSet::new();

        for (sym_idx, body_node) in fn_nodes {
            walk_body_iterative(
                body_node,
                source,
                sym_idx,
                &binding_names,
                &field_to_block,
                &own_functions,
                &mut file,
                &mut seen_calls,
                &mut seen_uniforms,
            );
        }

        Ok(file)
    }
}

/// The grammar rejects function definitions starting with a precision qualifier
/// (`highp float f() { ... }`, common in OpenGL ES). They carry no information for the index:
/// blank them before parsing, byte for byte, so every position still matches `source`.
/// Preprocessor lines stay as they are (`#define highp` without its name would swallow the
/// next line), and so does a word used as a name (`float precise(float x)`).
fn mask_precision(source: &str) -> std::borrow::Cow<'_, str> {
    let bytes = source.as_bytes();
    let is_ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b >= 0x80;
    let mut out: Option<String> = None;
    let mut copied = 0usize;
    let mut after_precision = false;
    let mut line_blank = true;
    let mut in_directive = false;
    let mut i = 0usize;
    while i < bytes.len() {
        if !is_ident(bytes[i]) {
            match bytes[i] {
                b'\n' => {
                    let line = bytes[..i].strip_suffix(b"\r").unwrap_or(&bytes[..i]);
                    in_directive = in_directive && line.ends_with(b"\\");
                    line_blank = true;
                }
                b'#' if line_blank => in_directive = true,
                b if !b.is_ascii_whitespace() => line_blank = false,
                _ => {}
            }
            i += 1;
            continue;
        }
        line_blank = false;
        let start = i;
        while i < bytes.len() && is_ident(bytes[i]) {
            i += 1;
        }
        let word = &bytes[start..i];
        if matches!(word, b"highp" | b"mediump" | b"lowp" | b"precise")
            && !after_precision
            && !in_directive
            && bytes[i..]
                .iter()
                .find(|b| !b.is_ascii_whitespace())
                .is_some_and(|&b| is_ident(b))
        {
            let buf = out.get_or_insert_with(|| String::with_capacity(source.len()));
            buf.push_str(&source[copied..start]);
            buf.extend(std::iter::repeat_n(' ', word.len()));
            copied = i;
        }
        after_precision = word == b"precision";
    }
    match out {
        Some(mut buf) => {
            buf.push_str(&source[copied..]);
            buf.into()
        }
        None => source.into(),
    }
}

const MAX_AST_DEPTH: usize = 512;
const MAX_INCLUDE_PATH_CHARS: usize = 256;

fn collect_declarations_iterative<'a>(
    root: Node<'a>,
    source: &str,
    file: &mut ExtractedFile,
    binding_names: &mut HashSet<String>,
    field_to_block: &mut HashMap<String, String>,
    fn_nodes: &mut Vec<(usize, Node<'a>)>,
    seen_includes: &mut HashSet<(String, u32)>,
) {
    let mut stack: Vec<(Node<'a>, usize)> = vec![(root, 0)];

    while let Some((container, depth)) = stack.pop() {
        if depth > MAX_AST_DEPTH {
            continue;
        }
        let alt_child = if is_preproc_branch_node(container.kind()) {
            container.child_by_field_name("alternative")
        } else {
            None
        };
        let cond_child = if matches!(container.kind(), "preproc_if" | "preproc_elif") {
            container.child_by_field_name("condition")
        } else {
            None
        };
        let name_child = if matches!(container.kind(), "preproc_ifdef" | "preproc_elifdef") {
            container.child_by_field_name("name")
        } else {
            None
        };

        let mut cursor = container.walk();
        let children: Vec<Node<'a>> = container.children(&mut cursor).collect();
        let mut preproc_to_push: Vec<(Node<'a>, usize)> = Vec::new();

        for (i, &child) in children.iter().enumerate() {
            if Some(child) == alt_child || Some(child) == cond_child || Some(child) == name_child {
                continue;
            }
            match child.kind() {
                "preproc_include" => {
                    if let Some(path_node) = child.child_by_field_name("path")
                        && let Some(raw) = node_text(path_node, source)
                    {
                        let cleaned = strip_include_quotes(raw.trim());
                        if is_valid_include_path(cleaned) {
                            let line = child.start_position().row as u32 + 1;
                            let dst = truncate_name(cleaned);
                            if seen_includes.insert((dst.clone(), line)) {
                                file.edges.push(ExtractedEdge {
                                    src_symbol_index: None,
                                    dst_name: dst,
                                    kind: EdgeKind::IncludesFile,
                                    line,
                                    receiver: None,
                                });
                            }
                        }
                    }
                }
                "preproc_def" | "preproc_function_def" => {
                    if let Some(name_node) = child.child_by_field_name("name")
                        && let Some(raw_name) = node_text(name_node, source)
                    {
                        let name = truncate_name(raw_name.trim());
                        if !name.is_empty() {
                            let signature = extract_line_signature(child, source);
                            let doc = extract_doc_from_slice(&children, i, source);
                            file.symbols.push(ExtractedSymbol {
                                parent_index: None,
                                kind: SymbolKind::Macro,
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
                }
                "function_definition" => {
                    if let Some(decl) = child.child_by_field_name("declarator")
                        && let Some(raw_name) = extract_declarator_ident(decl, source)
                    {
                        let name = truncate_name(&raw_name);
                        if !name.is_empty() {
                            let kind = if name == "main" {
                                SymbolKind::ShaderStage
                            } else {
                                SymbolKind::Function
                            };
                            let signature = extract_signature(child, source, &['{', ';']);
                            let doc = extract_doc_from_slice(&children, i, source);
                            let idx = file.symbols.len();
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
                            if let Some(body) = child.child_by_field_name("body") {
                                fn_nodes.push((idx, body));
                            }
                        }
                    }
                }
                "struct_specifier" => {
                    handle_struct_specifier(child, &children, i, source, file);
                }
                "declaration" => {
                    handle_declaration(
                        child,
                        &children,
                        i,
                        source,
                        file,
                        binding_names,
                        field_to_block,
                    );
                }
                kind if is_preproc_branch_node(kind) => {
                    if depth < MAX_AST_DEPTH {
                        preproc_to_push.push((child, depth + 1));
                    }
                }
                _ => {}
            }
        }

        // Push chained `#elif` / `#elifdef` / `#else` at the SAME depth so 2,000+ chains never hit
        // `MAX_AST_DEPTH`.
        if let Some(alt) = alt_child {
            stack.push((alt, depth));
        }
        for item in preproc_to_push.into_iter().rev() {
            stack.push(item);
        }
    }
}

fn is_preproc_branch_node(kind: &str) -> bool {
    matches!(
        kind,
        "preproc_if" | "preproc_ifdef" | "preproc_else" | "preproc_elif" | "preproc_elifdef"
    )
}

fn handle_struct_specifier(
    node: Node,
    siblings: &[Node],
    idx: usize,
    source: &str,
    file: &mut ExtractedFile,
) -> bool {
    if node.child_by_field_name("body").is_none() {
        return false;
    }
    let Some(name_node) = node.child_by_field_name("name") else {
        return false;
    };
    let Some(raw_name) = node_text(name_node, source) else {
        return false;
    };
    let name = truncate_name(raw_name.trim());
    if name.is_empty() {
        return false;
    }
    let signature = extract_signature(node, source, &['{', ';']);
    let doc = extract_doc_from_slice(siblings, idx, source);
    file.symbols.push(ExtractedSymbol {
        parent_index: None,
        kind: SymbolKind::Struct,
        name: name.clone(),
        qualified_name: name,
        signature,
        doc,
        start_line: node.start_position().row as u32 + 1,
        end_line: node.end_position().row as u32 + 1,
        is_declaration: false,
    });
    true
}

fn handle_declaration(
    node: Node,
    siblings: &[Node],
    idx: usize,
    source: &str,
    file: &mut ExtractedFile,
    binding_names: &mut HashSet<String>,
    field_to_block: &mut HashMap<String, String>,
) {
    // 1. Struct definition wrapped in a declaration (`struct VoxelHit { ... };`).
    if let Some(struct_node) = find_child_by_kind(node, "struct_specifier")
        && struct_node.child_by_field_name("body").is_some()
        && let Some(name_node) = struct_node.child_by_field_name("name")
        && let Some(raw_name) = node_text(name_node, source)
    {
        let name = truncate_name(raw_name.trim());
        if !name.is_empty() {
            let signature = extract_signature(node, source, &['{', ';']);
            let doc = extract_doc_from_slice(siblings, idx, source);
            file.symbols.push(ExtractedSymbol {
                parent_index: None,
                kind: SymbolKind::Struct,
                name: name.clone(),
                qualified_name: name,
                signature,
                doc,
                start_line: node.start_position().row as u32 + 1,
                end_line: node.end_position().row as u32 + 1,
                is_declaration: false,
            });
            // `uniform struct Light { ... } light;` also declares the binding `light`.
            if node.child_by_field_name("declarator").is_none() {
                return;
            }
        }
    }

    // 2. Function forward declaration (`vec3 shadeVoxel(vec3 p);`).
    if let Some(fn_decl) = find_declarator_of_kind(node, "function_declarator")
        && let Some(raw_name) = extract_declarator_ident(fn_decl, source)
    {
        let name = truncate_name(&raw_name);
        if !name.is_empty() {
            let signature = extract_signature(node, source, &[';']);
            let doc = extract_doc_from_slice(siblings, idx, source);
            file.symbols.push(ExtractedSymbol {
                parent_index: None,
                kind: SymbolKind::Function,
                name: name.clone(),
                qualified_name: name,
                signature,
                doc,
                start_line: node.start_position().row as u32 + 1,
                end_line: node.end_position().row as u32 + 1,
                is_declaration: true,
            });
            return;
        }
    }

    let qualifiers = collect_qualifiers(node, source);

    // 3. GLSL Interface Block (`layout(std140, binding = 0) uniform CameraUBO { ... } u_camera;`).
    if let Some(field_list) = find_child_by_kind(node, "field_declaration_list") {
        let mut block_name: Option<String> = None;
        let mut instance_name: Option<String> = None;
        let mut seen_list = false;
        let mut cursor = node.walk();
        for child in node.children(&mut cursor) {
            if child == field_list {
                seen_list = true;
                continue;
            }
            if !seen_list {
                if matches!(child.kind(), "identifier" | "type_identifier") {
                    block_name = node_text(child, source).map(|s| s.trim().to_string());
                }
            } else if child.kind() == "identifier" {
                instance_name = node_text(child, source).map(|s| s.trim().to_string());
                break;
            } else if child.kind() == "array_declarator" {
                instance_name = extract_declarator_ident(child, source);
                break;
            }
        }

        let is_binding = qualifiers.is_uniform || qualifiers.is_buffer;
        let doc = extract_doc_from_slice(siblings, idx, source);
        let signature = extract_signature(node, source, &['{', ';']);

        if is_binding {
            if let Some(inst) = instance_name.filter(|s| !s.is_empty()) {
                let name = truncate_name(&inst);
                let full_sig = if signature.contains(&name) {
                    signature
                } else {
                    truncate_chars(&format!("{signature} {name}"), 140)
                };
                binding_names.insert(name.clone());
                file.symbols.push(ExtractedSymbol {
                    parent_index: None,
                    kind: SymbolKind::Binding,
                    name: name.clone(),
                    qualified_name: name,
                    signature: full_sig,
                    doc,
                    start_line: node.start_position().row as u32 + 1,
                    end_line: node.end_position().row as u32 + 1,
                    is_declaration: false,
                });
            } else if let Some(bname) = block_name.filter(|s| !s.is_empty()) {
                let name = truncate_name(&bname);
                binding_names.insert(name.clone());
                for field_name in extract_block_fields(field_list, source) {
                    field_to_block.insert(field_name, name.clone());
                }
                file.symbols.push(ExtractedSymbol {
                    parent_index: None,
                    kind: SymbolKind::Binding,
                    name: name.clone(),
                    qualified_name: name,
                    signature,
                    doc,
                    start_line: node.start_position().row as u32 + 1,
                    end_line: node.end_position().row as u32 + 1,
                    is_declaration: false,
                });
            }
        } else if let Some(bname) = block_name.filter(|s| !s.is_empty()) {
            let name = truncate_name(&bname);
            file.symbols.push(ExtractedSymbol {
                parent_index: None,
                kind: SymbolKind::Struct,
                name: name.clone(),
                qualified_name: name,
                signature,
                doc,
                start_line: node.start_position().row as u32 + 1,
                end_line: node.end_position().row as u32 + 1,
                is_declaration: false,
            });
        }
        return;
    }

    // 4. Standalone `uniform`, `buffer`, `const`, or `shared` declarations.
    let kind = if qualifiers.is_uniform || qualifiers.is_buffer {
        Some(SymbolKind::Binding)
    } else if qualifiers.is_const {
        Some(SymbolKind::Const)
    } else if qualifiers.is_shared {
        Some(SymbolKind::Static)
    } else {
        None
    };

    if let Some(sym_kind) = kind {
        let signature = extract_signature(node, source, &[';']);
        let doc = extract_doc_from_slice(siblings, idx, source);
        let mut cursor = node.walk();
        for decl in node.children_by_field_name("declarator", &mut cursor) {
            if let Some(raw_name) = extract_declarator_ident(decl, source) {
                let name = truncate_name(&raw_name);
                if name.is_empty() {
                    continue;
                }
                if sym_kind == SymbolKind::Binding {
                    binding_names.insert(name.clone());
                }
                file.symbols.push(ExtractedSymbol {
                    parent_index: None,
                    kind: sym_kind,
                    name: name.clone(),
                    qualified_name: name,
                    signature: signature.clone(),
                    doc: doc.clone(),
                    start_line: node.start_position().row as u32 + 1,
                    end_line: node.end_position().row as u32 + 1,
                    is_declaration: false,
                });
            }
        }
    }
}

struct Qualifiers {
    is_uniform: bool,
    is_buffer: bool,
    is_const: bool,
    is_shared: bool,
}

fn collect_qualifiers(decl: Node, source: &str) -> Qualifiers {
    let mut q = Qualifiers {
        is_uniform: false,
        is_buffer: false,
        is_const: false,
        is_shared: false,
    };
    let mut cursor = decl.walk();
    for child in decl.children(&mut cursor) {
        match child.kind() {
            "uniform" => q.is_uniform = true,
            "buffer" => q.is_buffer = true,
            "shared" => q.is_shared = true,
            "type_qualifier" | "storage_class_specifier" => {
                if let Some(t) = node_text(child, source) {
                    for tok in t.split_whitespace() {
                        match tok {
                            "uniform" => q.is_uniform = true,
                            "buffer" => q.is_buffer = true,
                            "const" => q.is_const = true,
                            "shared" => q.is_shared = true,
                            _ => {}
                        }
                    }
                }
            }
            "field_declaration_list" | "init_declarator" | "array_declarator" => break,
            _ => {}
        }
    }
    q
}

fn extract_block_fields(field_list: Node, source: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cursor = field_list.walk();
    for child in field_list.children(&mut cursor) {
        if child.kind() == "field_declaration" {
            let mut dc = child.walk();
            for decl in child.children_by_field_name("declarator", &mut dc) {
                if let Some(name) = extract_declarator_ident(decl, source)
                    && !name.is_empty()
                {
                    out.push(truncate_name(&name));
                }
            }
        }
    }
    out
}

fn find_declarator_of_kind<'a>(decl: Node<'a>, target_kind: &str) -> Option<Node<'a>> {
    let mut cursor = decl.walk();
    for child in decl.children_by_field_name("declarator", &mut cursor) {
        let mut cur = child;
        for _ in 0..8 {
            if cur.kind() == target_kind {
                return Some(cur);
            }
            if let Some(inner) = cur.child_by_field_name("declarator") {
                cur = inner;
            } else {
                break;
            }
        }
    }
    None
}

fn extract_declarator_ident(mut node: Node, source: &str) -> Option<String> {
    for _ in 0..16 {
        match node.kind() {
            "identifier" | "field_identifier" | "type_identifier" => {
                let raw = node_text(node, source)?.trim();
                return (!raw.is_empty()).then(|| raw.to_string());
            }
            "function_declarator"
            | "array_declarator"
            | "pointer_declarator"
            | "init_declarator"
            | "attributed_declarator" => {
                node = node.child_by_field_name("declarator")?;
            }
            "parenthesized_declarator" => {
                let mut cursor = node.walk();
                node = node.children(&mut cursor).find(|c| c.is_named())?;
            }
            _ => {
                if let Some(inner) = node.child_by_field_name("declarator") {
                    node = inner;
                } else {
                    return None;
                }
            }
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn walk_body_iterative(
    root: Node,
    source: &str,
    src_sym_idx: usize,
    binding_names: &HashSet<String>,
    field_to_block: &HashMap<String, String>,
    own_functions: &HashSet<String>,
    file: &mut ExtractedFile,
    seen_calls: &mut HashSet<(Option<usize>, String, u32)>,
    seen_uniforms: &mut HashSet<(Option<usize>, String)>,
) {
    // `(node, depth, is_member_field)`
    let mut stack = vec![(root, 0usize, false)];
    while let Some((node, depth, is_member_field)) = stack.pop() {
        if depth > MAX_AST_DEPTH {
            continue;
        }
        let kind = node.kind();

        if kind == "call_expression" {
            if let Some(fn_node) = node.child_by_field_name("function") {
                let callee = match fn_node.kind() {
                    "identifier" => node_text(fn_node, source).map(|s| s.trim().to_string()),
                    "field_expression" => fn_node
                        .child_by_field_name("field")
                        .and_then(|f| node_text(f, source))
                        .map(|s| s.trim().to_string()),
                    _ => None,
                };
                if let Some(name) = callee
                    && !name.is_empty()
                    && (!is_glsl_builtin(&name) || own_functions.contains(&name))
                {
                    let line = node.start_position().row as u32 + 1;
                    let name = truncate_name(&name);
                    if seen_calls.insert((Some(src_sym_idx), name.clone(), line)) {
                        file.edges.push(ExtractedEdge {
                            src_symbol_index: Some(src_sym_idx),
                            dst_name: name,
                            kind: EdgeKind::Calls,
                            line,
                            receiver: None,
                        });
                    }
                }
                if depth < MAX_AST_DEPTH {
                    if let Some(args) = node.child_by_field_name("arguments") {
                        stack.push((args, depth + 1, false));
                    }
                    if fn_node.kind() == "field_expression"
                        && let Some(arg) = fn_node.child_by_field_name("argument")
                    {
                        stack.push((arg, depth + 1, false));
                    }
                }
            }
            continue;
        }

        if kind == "field_expression" {
            if depth < MAX_AST_DEPTH {
                if let Some(field) = node.child_by_field_name("field") {
                    stack.push((field, depth + 1, true));
                }
                if let Some(arg) = node.child_by_field_name("argument") {
                    stack.push((arg, depth + 1, false));
                }
            }
            continue;
        }

        if kind == "identifier"
            && !is_member_field
            && let Some(text) = node_text(node, source)
        {
            let trimmed = text.trim();
            if binding_names.contains(trimmed) {
                let dst = trimmed.to_string();
                if seen_uniforms.insert((Some(src_sym_idx), dst.clone())) {
                    file.edges.push(ExtractedEdge {
                        src_symbol_index: Some(src_sym_idx),
                        dst_name: dst,
                        kind: EdgeKind::ReadsUniform,
                        line: node.start_position().row as u32 + 1,
                        receiver: None,
                    });
                }
            } else if let Some(block_name) = field_to_block.get(trimmed)
                && seen_uniforms.insert((Some(src_sym_idx), block_name.clone()))
            {
                file.edges.push(ExtractedEdge {
                    src_symbol_index: Some(src_sym_idx),
                    dst_name: block_name.clone(),
                    kind: EdgeKind::ReadsUniform,
                    line: node.start_position().row as u32 + 1,
                    receiver: None,
                });
            }
            continue;
        }

        if depth < MAX_AST_DEPTH {
            let mut cursor = node.walk();
            let children: Vec<Node> = node.children(&mut cursor).collect();
            for child in children.into_iter().rev() {
                if child.is_named() {
                    stack.push((child, depth + 1, false));
                }
            }
        }
    }
}

fn find_child_by_kind<'a>(node: Node<'a>, kind: &str) -> Option<Node<'a>> {
    let mut cursor = node.walk();
    node.children(&mut cursor).find(|c| c.kind() == kind)
}

fn strip_include_quotes(raw: &str) -> &str {
    if let Some(inner) = raw.strip_prefix('"').and_then(|s| s.strip_suffix('"')) {
        return inner;
    }
    if let Some(inner) = raw.strip_prefix('<').and_then(|s| s.strip_suffix('>')) {
        return inner;
    }
    raw
}

fn is_valid_include_path(path: &str) -> bool {
    !path.is_empty()
        && path.chars().count() <= MAX_INCLUDE_PATH_CHARS
        && !path.chars().any(char::is_control)
}

/// O(1)-indexed backward sibling scan over the already-collected `children` slice.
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
            if let Some(rest) = trimmed.strip_prefix("//") {
                lines.push(rest.trim().to_string());
            } else if let Some(inner) = trimmed
                .strip_prefix("/*")
                .and_then(|s| s.strip_suffix("*/"))
            {
                let cleaned = inner
                    .lines()
                    .map(|l| l.trim().trim_start_matches('*').trim())
                    .filter(|l| !l.is_empty())
                    .collect::<Vec<_>>()
                    .join(" ");
                if !cleaned.is_empty() {
                    lines.push(cleaned);
                }
            } else {
                break;
            }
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

fn extract_line_signature(node: Node, source: &str) -> String {
    let start = node.start_byte();
    let end = node.end_byte().min(source.len());
    let raw = source.get(start..end).unwrap_or("");
    let cut = raw.find('\n').unwrap_or(raw.len());
    truncate_chars(&collapse_ws(&raw[..cut]), 140)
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

fn is_glsl_builtin(name: &str) -> bool {
    matches!(
        name,
        // Scalar/vector/matrix constructors & types
        "float"
            | "double"
            | "int"
            | "uint"
            | "bool"
            | "vec2"
            | "vec3"
            | "vec4"
            | "dvec2"
            | "dvec3"
            | "dvec4"
            | "ivec2"
            | "ivec3"
            | "ivec4"
            | "uvec2"
            | "uvec3"
            | "uvec4"
            | "bvec2"
            | "bvec3"
            | "bvec4"
            | "mat2"
            | "mat3"
            | "mat4"
            | "mat2x2"
            | "mat2x3"
            | "mat2x4"
            | "mat3x2"
            | "mat3x3"
            | "mat3x4"
            | "mat4x2"
            | "mat4x3"
            | "mat4x4"
            | "dmat2"
            | "dmat3"
            | "dmat4"
            | "dmat2x2"
            | "dmat2x3"
            | "dmat2x4"
            | "dmat3x2"
            | "dmat3x3"
            | "dmat3x4"
            | "dmat4x2"
            | "dmat4x3"
            | "dmat4x4"
            // Angle & trigonometry
            | "radians"
            | "degrees"
            | "sin"
            | "cos"
            | "tan"
            | "asin"
            | "acos"
            | "atan"
            | "sinh"
            | "cosh"
            | "tanh"
            | "asinh"
            | "acosh"
            | "atanh"
            // Exponential
            | "pow"
            | "exp"
            | "log"
            | "exp2"
            | "log2"
            | "sqrt"
            | "inversesqrt"
            // Common
            | "abs"
            | "sign"
            | "floor"
            | "trunc"
            | "round"
            | "roundEven"
            | "ceil"
            | "fract"
            | "mod"
            | "modf"
            | "min"
            | "max"
            | "clamp"
            | "mix"
            | "step"
            | "smoothstep"
            | "isnan"
            | "isinf"
            | "floatBitsToInt"
            | "floatBitsToUint"
            | "intBitsToFloat"
            | "uintBitsToFloat"
            | "fma"
            | "frexp"
            | "ldexp"
            // Pack/unpack
            | "packUnorm2x16"
            | "packSnorm2x16"
            | "packUnorm4x8"
            | "packSnorm4x8"
            | "unpackUnorm2x16"
            | "unpackSnorm2x16"
            | "unpackUnorm4x8"
            | "unpackSnorm4x8"
            | "packHalf2x16"
            | "unpackHalf2x16"
            | "packDouble2x32"
            | "unpackDouble2x32"
            // Geometric
            | "length"
            | "distance"
            | "dot"
            | "cross"
            | "normalize"
            | "ftransform"
            | "faceforward"
            | "reflect"
            | "refract"
            // Matrix
            | "matrixCompMult"
            | "outerProduct"
            | "transpose"
            | "determinant"
            | "inverse"
            // Vector relational
            | "lessThan"
            | "lessThanEqual"
            | "greaterThan"
            | "greaterThanEqual"
            | "equal"
            | "notEqual"
            | "any"
            | "all"
            | "not"
            // Integer & bitfield
            | "uaddCarry"
            | "usubBorrow"
            | "umulExtended"
            | "imulExtended"
            | "bitfieldExtract"
            | "bitfieldInsert"
            | "bitfieldReverse"
            | "bitCount"
            | "findLSB"
            | "findMSB"
            // Texture
            | "texture"
            | "texture2D"
            | "textureCube"
            | "texture3D"
            | "textureSize"
            | "textureQueryLod"
            | "textureQueryLevels"
            | "textureSamples"
            | "textureProj"
            | "textureLod"
            | "textureOffset"
            | "texelFetch"
            | "texelFetchOffset"
            | "textureProjOffset"
            | "textureLodOffset"
            | "textureProjLod"
            | "textureProjLodOffset"
            | "textureGrad"
            | "textureGradOffset"
            | "textureProjGrad"
            | "textureProjGradOffset"
            | "textureGather"
            | "textureGatherOffset"
            | "textureGatherOffsets"
            // Atomic & image
            | "atomicCounterIncrement"
            | "atomicCounterDecrement"
            | "atomicCounter"
            | "atomicCounterAdd"
            | "atomicCounterSubtract"
            | "atomicCounterMin"
            | "atomicCounterMax"
            | "atomicCounterAnd"
            | "atomicCounterOr"
            | "atomicCounterXor"
            | "atomicCounterExchange"
            | "atomicCounterCompSwap"
            | "atomicAdd"
            | "atomicMin"
            | "atomicMax"
            | "atomicAnd"
            | "atomicOr"
            | "atomicXor"
            | "atomicExchange"
            | "atomicCompSwap"
            | "imageSize"
            | "imageSamples"
            | "imageLoad"
            | "imageStore"
            | "imageAtomicAdd"
            | "imageAtomicMin"
            | "imageAtomicMax"
            | "imageAtomicAnd"
            | "imageAtomicOr"
            | "imageAtomicXor"
            | "imageAtomicExchange"
            | "imageAtomicCompSwap"
            // Derivatives & interpolation
            | "dFdx"
            | "dFdy"
            | "dFdxFine"
            | "dFdyFine"
            | "dFdxCoarse"
            | "dFdyCoarse"
            | "fwidth"
            | "fwidthFine"
            | "fwidthCoarse"
            | "interpolateAtCentroid"
            | "interpolateAtSample"
            | "interpolateAtOffset"
            // Barriers & sync
            | "barrier"
            | "memoryBarrier"
            | "memoryBarrierAtomicCounter"
            | "memoryBarrierBuffer"
            | "memoryBarrierShared"
            | "memoryBarrierImage"
            | "groupMemoryBarrier"
            // Geometry
            | "EmitStreamVertex"
            | "EndStreamPrimitive"
            | "EmitVertex"
            | "EndPrimitive"
            // Ray tracing & ray query
            | "traceRayEXT"
            | "reportIntersectionEXT"
            | "ignoreIntersectionEXT"
            | "terminateRayEXT"
            | "executeCallableEXT"
            | "rayQueryInitializeEXT"
            | "rayQueryProceedEXT"
            | "rayQueryTerminateEXT"
            | "rayQueryGenerateIntersectionEXT"
            | "rayQueryConfirmIntersectionEXT"
            | "rayQueryGetIntersectionTypeEXT"
            // Subgroups
            | "subgroupBarrier"
            | "subgroupMemoryBarrier"
            | "subgroupElect"
            | "subgroupAll"
            | "subgroupAny"
            | "subgroupAllEqual"
            | "subgroupBroadcast"
            | "subgroupBroadcastFirst"
            | "subgroupBallot"
            | "subgroupShuffle"
            | "subgroupAdd"
            | "subgroupMul"
            | "subgroupMin"
            | "subgroupMax"
            | "subgroupAnd"
            | "subgroupOr"
            | "subgroupXor"
            | "subgroupInclusiveAdd"
            | "subgroupExclusiveAdd"
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extracts_glsl_symbols_blocks_includes_and_uniform_reads() {
        let src = r#"#version 450
#extension GL_GOOGLE_include_directive : require
#include "noise.glsl"

#define MAX_STEPS 64

const float PI = 3.14159265;
shared uint s_cache[256];

// Ray hit result
struct VoxelHit {
    float dist;
    vec3 normal;
};

layout(std140, binding = 0) uniform CameraUBO {
    mat4 view;
} u_camera;

layout(std430, binding = 1) buffer VoxelChunk {
    uint voxels[];
};

layout(binding = 2) uniform sampler2D t_albedo;

vec3 shadeVoxel(vec3 p);

/// Computes lighting for a voxel surface.
vec3 shadeVoxel(vec3 p) {
    float n = fbm3d(p);
    uint v = voxels[0];
    VoxelHit other;
    other.voxels = 1;
    vec4 tex = texture(t_albedo, p.xy);
    return vec3(n + float(v)) * tex.rgb * (u_camera.view[0].xyz);
}

void main() {
    vec3 col = shadeVoxel(vec3(0.0));
    gl_FragColor = vec4(clamp(col, 0.0, 1.0), 1.0);
}
"#;

        let ex = GlslExtractor.extract(src).expect("glsl extract should succeed");

        assert!(
            ex.symbols
                .iter()
                .any(|s| s.kind == SymbolKind::Macro && s.name == "MAX_STEPS")
        );
        assert!(
            ex.symbols
                .iter()
                .any(|s| s.kind == SymbolKind::Const && s.name == "PI")
        );
        assert!(
            ex.symbols
                .iter()
                .any(|s| s.kind == SymbolKind::Static && s.name == "s_cache")
        );
        let hit = ex
            .symbols
            .iter()
            .find(|s| s.kind == SymbolKind::Struct && s.name == "VoxelHit")
            .expect("VoxelHit struct");
        assert!(hit.doc.contains("Ray hit result"));

        assert!(
            ex.symbols
                .iter()
                .any(|s| s.kind == SymbolKind::Binding && s.name == "u_camera")
        );
        assert!(
            ex.symbols
                .iter()
                .any(|s| s.kind == SymbolKind::Binding && s.name == "VoxelChunk")
        );
        assert!(
            ex.symbols
                .iter()
                .any(|s| s.kind == SymbolKind::Binding && s.name == "t_albedo")
        );

        assert!(
            ex.symbols
                .iter()
                .any(|s| s.kind == SymbolKind::Function && s.name == "shadeVoxel" && s.is_declaration),
            "forward declaration expected"
        );
        let shade_def = ex
            .symbols
            .iter()
            .find(|s| s.kind == SymbolKind::Function && s.name == "shadeVoxel" && !s.is_declaration)
            .expect("shadeVoxel definition");
        assert!(shade_def.doc.contains("Computes lighting"));

        assert!(
            ex.symbols
                .iter()
                .any(|s| s.kind == SymbolKind::ShaderStage && s.name == "main")
        );

        assert!(
            ex.edges
                .iter()
                .any(|e| e.kind == EdgeKind::IncludesFile && e.dst_name == "noise.glsl")
        );

        let calls: Vec<&str> = ex
            .edges
            .iter()
            .filter(|e| e.kind == EdgeKind::Calls)
            .map(|e| e.dst_name.as_str())
            .collect();
        assert!(calls.contains(&"fbm3d"), "{calls:?}");
        assert!(calls.contains(&"shadeVoxel"), "{calls:?}");
        assert!(
            !calls.iter().any(|c| matches!(*c, "vec3" | "vec4" | "texture" | "clamp" | "float")),
            "builtins should be filtered: {calls:?}"
        );

        let reads: Vec<&str> = ex
            .edges
            .iter()
            .filter(|e| e.kind == EdgeKind::ReadsUniform)
            .map(|e| e.dst_name.as_str())
            .collect();
        assert!(reads.contains(&"u_camera"), "{reads:?}");
        assert!(reads.contains(&"VoxelChunk"), "{reads:?}");
        assert!(reads.contains(&"t_albedo"), "{reads:?}");
    }

    #[test]
    fn unnamed_block_field_member_access_is_not_uniform_read() {
        let src = r#"#version 450
layout(std430, binding = 0) buffer VoxelChunk {
    uint voxels[];
};
struct Bag {
    uint voxels;
};
void main() {
    Bag b;
    b.voxels = 1u;
}
"#;
        let ex = GlslExtractor.extract(src).expect("extract should succeed");
        assert!(
            !ex.edges
                .iter()
                .any(|e| e.kind == EdgeKind::ReadsUniform && e.dst_name == "VoxelChunk"),
            "b.voxels member access must not attribute a read to VoxelChunk: {:?}",
            ex.edges
        );
    }

    #[test]
    fn handles_deeply_nested_parens_and_long_elif_chain() {
        let depth = 8_000;
        let mut nested = String::with_capacity(depth * 2 + 64);
        nested.push_str("float deep() { return ");
        for _ in 0..depth {
            nested.push('(');
        }
        nested.push_str("1.0");
        for _ in 0..depth {
            nested.push(')');
        }
        nested.push_str("; }\n");

        let ex = GlslExtractor.extract(&nested).expect("nested parens");
        assert!(ex.symbols.iter().any(|s| s.name == "deep"));

        let mut chain = String::from("#if A == 0\nvoid f0() {}\n");
        for i in 1..2_000 {
            chain.push_str(&format!("#elif A == {i}\nvoid f{i}() {{}}\n"));
        }
        chain.push_str("#else\nvoid tail_fn() {}\n#endif\n");

        let ex2 = GlslExtractor.extract(&chain).expect("long elif chain");
        assert!(
            ex2.symbols.iter().any(|s| s.name == "tail_fn"),
            "final #else branch symbol must be extracted"
        );
    }

    #[test]
    fn extracts_precision_qualified_functions_user_shadows_and_uniform_struct_binding() {
        let src = r#"precision highp float;

highp float foo(highp float x) {
    return x;
}

mediump vec3 bar(mediump vec3 v) {
    return v * foo(1.0);
}

lowp float baz() {
    return foo(0.5);
}

mat3 inverse(mat3 m) {
    return m;
}

float round(float x) {
    return x;
}

uniform struct Light {
    vec3 pos;
} light;

void main() {
    vec3 a = bar(light.pos);
    float b = baz() + round(a.x);
    mat3 c = inverse(mat3(b));
    gl_FragColor = vec4(c[0], 1.0);
}
"#;
        let ex = GlslExtractor.extract(src).expect("glsl extract should succeed");

        let foo = ex
            .symbols
            .iter()
            .find(|s| s.kind == SymbolKind::Function && s.name == "foo")
            .expect("highp foo");
        assert_eq!(foo.start_line, 3);
        let bar = ex
            .symbols
            .iter()
            .find(|s| s.kind == SymbolKind::Function && s.name == "bar")
            .expect("mediump bar");
        assert_eq!(bar.start_line, 7);
        let baz = ex
            .symbols
            .iter()
            .find(|s| s.kind == SymbolKind::Function && s.name == "baz")
            .expect("lowp baz");
        assert_eq!(baz.start_line, 11);

        assert!(
            ex.symbols
                .iter()
                .any(|s| s.kind == SymbolKind::Struct && s.name == "Light"),
            "expected struct Light: {:?}",
            ex.symbols
        );
        assert!(
            ex.symbols
                .iter()
                .any(|s| s.kind == SymbolKind::Binding && s.name == "light"),
            "expected binding light: {:?}",
            ex.symbols
        );

        let calls: Vec<&str> = ex
            .edges
            .iter()
            .filter(|e| e.kind == EdgeKind::Calls)
            .map(|e| e.dst_name.as_str())
            .collect();
        for expected in ["foo", "bar", "baz", "inverse", "round"] {
            assert!(calls.contains(&expected), "missing call to {expected}: {calls:?}");
        }
        assert!(
            ex.edges
                .iter()
                .any(|e| e.kind == EdgeKind::ReadsUniform && e.dst_name == "light"),
            "expected ReadsUniform for light: {:?}",
            ex.edges
        );

        // Builtins without a user-defined shadow stay filtered out.
        let builtin_only = "void main() { float y = round(1.5); mat3 m = inverse(mat3(y)); }";
        let ex_b = GlslExtractor.extract(builtin_only).expect("builtin-only glsl");
        assert!(
            !ex_b
                .edges
                .iter()
                .any(|e| e.kind == EdgeKind::Calls && matches!(e.dst_name.as_str(), "round" | "inverse")),
            "unshadowed builtins should remain filtered: {:?}",
            ex_b.edges
        );
    }

    #[test]
    fn precision_words_in_directives_and_names_are_kept() {
        let functions = |src: &str| -> Vec<String> {
            let file = GlslExtractor.extract(src).unwrap();
            file.symbols
                .iter()
                .filter(|s| s.kind == SymbolKind::Function)
                .map(|s| s.name.clone())
                .collect()
        };
        for directive in ["#define highp", "# define lowp", "#undef mediump", "#define P highp"] {
            for eol in ["\n", "\r\n"] {
                let src = format!("{directive}{eol}float g() {{ return 1.0; }}{eol}");
                assert_eq!(functions(&src), ["g"], "{src:?}");
            }
        }
        assert_eq!(
            functions("#define P \\\n highp\nfloat g() { return 1.0; }\nhighp float h() { return g(); }\n"),
            ["g", "h"]
        );
        assert_eq!(functions("float precise(float x) { return x; }\n"), ["precise"]);
        assert_eq!(functions("  highp float f() { return 1.0; }\n"), ["f"]);
    }
}
