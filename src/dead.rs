use std::collections::{HashMap, HashSet, VecDeque};
use std::fmt::Write as _;
use std::path::Path;

use anyhow::Result;
use tree_sitter::Parser;

use crate::db::{Database, languages_compatible};
use crate::extract::parse_with_timeout;
use crate::model::{Confidence, EdgeKind, FileMeta, Language, SymbolKind, SymbolRecord};
use crate::query::{ConfinedRead, read_confined_file_with_limit, resolve_target, sanitize_inline};

const MAX_DEAD_SCAN_TOTAL_BYTES: usize = 64 * 1024 * 1024;
const MAX_DEAD_SCAN_FILE_BYTES: u64 = 16 * 1024 * 1024;
const MAX_PARENT_HOPS: usize = 32;
const MAX_ATTR_LOOKBACK_LINES: usize = 200;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum NodeRef {
    Sym(i64),
    FileTop(i64),
    Hub(u32),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum LangGroup {
    Rust,
    Wgsl,
    Glsl,
    Python,
    Cpp,
    JsTs,
    Zig,
    Other,
}

impl LangGroup {
    fn from_lang(lang: &str) -> Self {
        match lang {
            "rust" => LangGroup::Rust,
            "wgsl" => LangGroup::Wgsl,
            "glsl" => LangGroup::Glsl,
            "python" => LangGroup::Python,
            "cpp" => LangGroup::Cpp,
            "javascript" | "typescript" => LangGroup::JsTs,
            "zig" => LangGroup::Zig,
            _ => LangGroup::Other,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum HubSources {
    None,
    One(NodeRef),
    Many,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum HubSourceFiles {
    None,
    One(i64),
    Many,
}

/// Shared fan-out hubs prevent O(N^2) edge blowup when many symbols share the same name
/// (e.g. thousands of `fn a() { a() }` homonyms).
struct HubTable {
    targets: Vec<Vec<i64>>,
    sources: Vec<HubSources>,
    source_files: Vec<HubSourceFiles>,
}

impl HubTable {
    fn new() -> Self {
        Self {
            targets: Vec::new(),
            sources: Vec::new(),
            source_files: Vec::new(),
        }
    }

    fn alloc(&mut self, mut targets: Vec<i64>) -> u32 {
        targets.sort_unstable();
        targets.dedup();
        let id = self.targets.len() as u32;
        self.targets.push(targets);
        self.sources.push(HubSources::None);
        self.source_files.push(HubSourceFiles::None);
        id
    }

    fn record_source(&mut self, hub_id: u32, src: NodeRef, src_fid: Option<i64>) {
        let i = hub_id as usize;
        self.sources[i] = match self.sources[i] {
            HubSources::None => HubSources::One(src),
            HubSources::One(prev) if prev == src => HubSources::One(prev),
            _ => HubSources::Many,
        };
        if let Some(fid) = src_fid {
            self.source_files[i] = match self.source_files[i] {
                HubSourceFiles::None => HubSourceFiles::One(fid),
                HubSourceFiles::One(prev) if prev == fid => HubSourceFiles::One(prev),
                _ => HubSourceFiles::Many,
            };
        }
    }
}

#[derive(Debug, Clone, Copy)]
enum CachedTarget {
    None,
    One(i64),
    Hub(u32),
}

#[derive(Debug, Clone)]
struct RawTokenHit {
    start_byte: usize,
    end_byte: usize,
    line: u32,
    ident: String,
}

#[derive(Debug, Clone)]
struct FilteredToken {
    line: u32,
    ident: String,
}

#[derive(Debug, Clone)]
enum SpanOwner {
    Single { sym_id: i64 },
    Multi { all_same_name: Option<String> },
}

#[derive(Debug, Clone)]
struct CollapsedSpan {
    start_line: u32,
    end_line: u32,
    owner: SpanOwner,
}

struct FileCache {
    contents: HashMap<i64, String>,
    line_starts: HashMap<i64, Vec<usize>>,
    extern_c: HashMap<i64, Vec<(u32, u32)>>,
    rust_attrs: HashMap<(i64, u32), (bool, bool)>,
    cpp_extern_lines: HashMap<(i64, u32), bool>,
    failed: HashSet<i64>,
    total_bytes: usize,
    unscanned_files: HashSet<i64>,
}

impl FileCache {
    fn new() -> Self {
        Self {
            contents: HashMap::new(),
            line_starts: HashMap::new(),
            extern_c: HashMap::new(),
            rust_attrs: HashMap::new(),
            cpp_extern_lines: HashMap::new(),
            failed: HashSet::new(),
            total_bytes: 0,
            unscanned_files: HashSet::new(),
        }
    }

    fn load(&mut self, repo_root: &Path, file_id: i64, rel_path: &str) -> bool {
        if self.failed.contains(&file_id) {
            return false;
        }
        if self.contents.contains_key(&file_id) {
            return true;
        }
        if self.total_bytes >= MAX_DEAD_SCAN_TOTAL_BYTES {
            self.failed.insert(file_id);
            self.unscanned_files.insert(file_id);
            return false;
        }
        match read_confined_file_with_limit(repo_root, rel_path, MAX_DEAD_SCAN_FILE_BYTES) {
            Ok(ConfinedRead::Content(text)) => {
                if self.total_bytes.saturating_add(text.len()) > MAX_DEAD_SCAN_TOTAL_BYTES {
                    self.failed.insert(file_id);
                    self.unscanned_files.insert(file_id);
                    return false;
                }
                self.total_bytes += text.len();
                let mut starts = vec![0usize];
                starts.extend(
                    text.bytes()
                        .enumerate()
                        .filter(|&(_, b)| b == b'\n')
                        .map(|(i, _)| i + 1),
                );
                self.line_starts.insert(file_id, starts);
                if text.contains("extern \"C\"") {
                    self.extern_c.insert(file_id, extern_c_ranges(&text));
                }
                self.contents.insert(file_id, text);
                true
            }
            Ok(ConfinedRead::Unavailable(_)) | Err(_) => {
                self.failed.insert(file_id);
                self.unscanned_files.insert(file_id);
                false
            }
        }
    }

    fn get(&self, file_id: i64) -> Option<(&str, &[usize])> {
        Some((
            self.contents.get(&file_id)?.as_str(),
            self.line_starts.get(&file_id)?.as_slice(),
        ))
    }

    fn rust_attr(&mut self, file_id: i64, start_line: u32) -> (bool, bool) {
        if let Some(&res) = self.rust_attrs.get(&(file_id, start_line)) {
            return res;
        }
        let res = match (self.contents.get(&file_id), self.line_starts.get(&file_id)) {
            (Some(content), Some(starts)) => rust_attr_status(content, starts, start_line),
            _ => (false, false),
        };
        self.rust_attrs.insert((file_id, start_line), res);
        res
    }

    fn cpp_is_extern_c(&mut self, file_id: i64, start_line: u32) -> bool {
        let Some(ranges) = self.extern_c.get(&file_id) else {
            return false;
        };
        let at = ranges.partition_point(|&(a, _)| a <= start_line);
        if at > 0 && ranges[at - 1].1 >= start_line {
            return true;
        }
        if let Some(&cached) = self.cpp_extern_lines.get(&(file_id, start_line)) {
            return cached;
        }
        let res = match (self.contents.get(&file_id), self.line_starts.get(&file_id)) {
            (Some(content), Some(starts)) => {
                let line_idx = (start_line as usize).saturating_sub(1);
                get_line(content, starts, line_idx).contains("extern \"C\"")
                    || (line_idx > 0
                        && get_line(content, starts, line_idx - 1).contains("extern \"C\""))
            }
            _ => false,
        };
        self.cpp_extern_lines.insert((file_id, start_line), res);
        res
    }
}

struct DeadIndex {
    files_by_id: HashMap<i64, FileMeta>,
    symbols: Vec<SymbolRecord>,
    sym_by_id: HashMap<i64, usize>,
    syms_by_file: HashMap<i64, Vec<usize>>,
    syms_by_name: HashMap<String, Vec<usize>>,
    syms_by_qname: HashMap<String, Vec<usize>>,
    syms_by_tail: HashMap<String, Vec<usize>>,
    collapsed_spans_by_file: HashMap<i64, Vec<CollapsedSpan>>,
    non_pub_types_by_file: HashMap<i64, HashSet<String>>,
    cpp_decl_qnames: HashSet<String>,
    cpp_decl_names: HashSet<String>,
    ctors_by_type_id: HashMap<i64, Vec<i64>>,
    ctors_by_type_qname: HashMap<String, Vec<i64>>,
}

impl DeadIndex {
    fn build(files_map: HashMap<String, FileMeta>, symbols: Vec<SymbolRecord>) -> Self {
        let mut files_by_id = HashMap::with_capacity(files_map.len());
        for meta in files_map.into_values() {
            files_by_id.insert(meta.id, meta);
        }

        let mut sym_by_id = HashMap::with_capacity(symbols.len());
        let mut syms_by_file: HashMap<i64, Vec<usize>> = HashMap::new();
        let mut syms_by_name: HashMap<String, Vec<usize>> = HashMap::new();
        let mut syms_by_qname: HashMap<String, Vec<usize>> = HashMap::new();
        let mut syms_by_tail: HashMap<String, Vec<usize>> = HashMap::new();
        let mut raw_spans_by_file: HashMap<i64, Vec<(u32, u32, usize, bool)>> = HashMap::new();
        let mut non_pub_types_by_file: HashMap<i64, HashSet<String>> = HashMap::new();
        let mut cpp_decl_qnames: HashSet<String> = HashSet::new();
        let mut cpp_decl_names: HashSet<String> = HashSet::new();

        for (idx, sym) in symbols.iter().enumerate() {
            sym_by_id.insert(sym.id, idx);
            syms_by_file.entry(sym.file_id).or_default().push(idx);
            syms_by_name.entry(sym.name.clone()).or_default().push(idx);
            syms_by_qname
                .entry(sym.qualified_name.clone())
                .or_default()
                .push(idx);
            if let Some((_, tail)) = sym.qualified_name.rsplit_once("::") {
                syms_by_tail.entry(tail.to_string()).or_default().push(idx);
            }

            let is_callable = matches!(
                sym.kind,
                SymbolKind::Function | SymbolKind::Method | SymbolKind::ShaderStage
            );
            raw_spans_by_file.entry(sym.file_id).or_default().push((
                sym.start_line,
                sym.end_line,
                idx,
                is_callable,
            ));

            if matches!(sym.language.as_str(), "rust" | "zig")
                && matches!(sym.kind, SymbolKind::Struct | SymbolKind::Enum)
                && !sym.signature.starts_with("pub ")
            {
                non_pub_types_by_file
                    .entry(sym.file_id)
                    .or_default()
                    .insert(sym.name.clone());
            }

            if sym.language == "cpp" && sym.is_declaration {
                cpp_decl_qnames.insert(sym.qualified_name.clone());
                cpp_decl_names.insert(sym.name.clone());
            }
        }

        // Collapse symbols sharing the exact same (start_line, end_line) so span lookup
        // stays O(1) amortized even when thousands of functions are packed onto one line.
        let mut collapsed_spans_by_file: HashMap<i64, Vec<CollapsedSpan>> = HashMap::new();
        for (fid, mut raw) in raw_spans_by_file {
            raw.sort_unstable_by(|a, b| {
                a.0.cmp(&b.0)
                    .then_with(|| b.1.cmp(&a.1))
                    .then_with(|| b.3.cmp(&a.3))
                    .then_with(|| a.2.cmp(&b.2))
            });
            let mut out: Vec<CollapsedSpan> = Vec::with_capacity(raw.len());
            let mut i = 0;
            while i < raw.len() {
                let (s, e, first_idx, first_callable) = raw[i];
                let mut j = i + 1;
                while j < raw.len() && raw[j].0 == s && raw[j].1 == e {
                    j += 1;
                }
                let owner = if j == i + 1 {
                    SpanOwner::Single {
                        sym_id: symbols[first_idx].id,
                    }
                } else {
                    let first_name = symbols[first_idx].name.as_str();
                    let all_same_callable_name = first_callable
                        && raw[i + 1..j].iter().all(|&(_, _, sidx, callable)| {
                            callable && symbols[sidx].name == first_name
                        });
                    SpanOwner::Multi {
                        all_same_name: if all_same_callable_name {
                            Some(first_name.to_string())
                        } else {
                            None
                        },
                    }
                };
                out.push(CollapsedSpan {
                    start_line: s,
                    end_line: e,
                    owner,
                });
                i = j;
            }
            collapsed_spans_by_file.insert(fid, out);
        }

        let mut ctors_by_type_id: HashMap<i64, Vec<i64>> = HashMap::new();
        let mut ctors_by_type_qname: HashMap<String, Vec<i64>> = HashMap::new();
        for sym in &symbols {
            if sym.kind != SymbolKind::Method || sym.is_declaration {
                continue;
            }
            if let Some(pid) = sym.parent_id
                && let Some(&pidx) = sym_by_id.get(&pid)
            {
                let parent = &symbols[pidx];
                if matches!(parent.kind, SymbolKind::Class | SymbolKind::Struct)
                    && (sym.name == "constructor"
                        || sym.name == "__init__"
                        || sym.name == parent.name)
                {
                    ctors_by_type_id.entry(parent.id).or_default().push(sym.id);
                }
            }
            if let Some((owner, method_name)) = sym.qualified_name.rsplit_once("::") {
                let owner_tail = owner.rsplit_once("::").map(|(_, t)| t).unwrap_or(owner);
                if method_name == "constructor"
                    || method_name == "__init__"
                    || method_name == owner_tail
                {
                    ctors_by_type_qname
                        .entry(owner.to_string())
                        .or_default()
                        .push(sym.id);
                }
            }
        }

        Self {
            files_by_id,
            symbols,
            sym_by_id,
            syms_by_file,
            syms_by_name,
            syms_by_qname,
            syms_by_tail,
            collapsed_spans_by_file,
            non_pub_types_by_file,
            cpp_decl_qnames,
            cpp_decl_names,
            ctors_by_type_id,
            ctors_by_type_qname,
        }
    }

    fn enclosing_callable(&self, sym: &SymbolRecord) -> Option<&SymbolRecord> {
        // Zig generic types are functions returning a struct (`fn List(comptime T: type) type`):
        // their methods are type members reachable from anywhere, not local functions.
        if sym.language == "zig" && sym.kind == SymbolKind::Method {
            return None;
        }
        let mut cur_parent = sym.parent_id;
        let mut hops = 0usize;
        while let Some(pid) = cur_parent {
            if hops >= MAX_PARENT_HOPS {
                break;
            }
            hops += 1;
            let &pidx = self.sym_by_id.get(&pid)?;
            let parent = &self.symbols[pidx];
            if matches!(parent.kind, SymbolKind::Function | SymbolKind::Method) {
                return Some(parent);
            }
            cur_parent = parent.parent_id;
        }
        None
    }

    /// Maps references originating in non-callable symbols (`const`, `static`, `struct`, `class`,
    /// `mod`, `macro`) to their enclosing callable, or else to `FileTop(file_id)`.
    fn owner_node(&self, sym_id: i64, file_id: i64) -> NodeRef {
        if let Some(&idx) = self.sym_by_id.get(&sym_id) {
            let sym = &self.symbols[idx];
            if matches!(
                sym.kind,
                SymbolKind::Function | SymbolKind::Method | SymbolKind::ShaderStage
            ) {
                return NodeRef::Sym(sym_id);
            }
            if let Some(enc) = self.enclosing_callable(sym) {
                return NodeRef::Sym(enc.id);
            }
        }
        NodeRef::FileTop(file_id)
    }

    fn is_exempt(
        &self,
        sym: &SymbolRecord,
        repo_root: &Path,
        cache: &mut FileCache,
    ) -> (bool, bool) {
        if is_test_file(&sym.file_path) {
            return (true, true);
        }

        // Walk parent chain for test modules, Rust trait impls, or attributed impl blocks.
        let mut cur_parent = sym.parent_id;
        let mut hops = 0usize;
        let mut parent_impl_line: Option<u32> = None;
        while let Some(pid) = cur_parent {
            if hops >= MAX_PARENT_HOPS {
                break;
            }
            hops += 1;
            if let Some(&pidx) = self.sym_by_id.get(&pid) {
                let parent = &self.symbols[pidx];
                if parent.kind == SymbolKind::Module
                    && matches!(parent.name.as_str(), "tests" | "test")
                {
                    return (true, true);
                }
                if parent.kind == SymbolKind::Impl {
                    if parent.name.contains(" for ") {
                        return (true, false);
                    }
                    if parent_impl_line.is_none() {
                        parent_impl_line = Some(parent.start_line);
                    }
                }
                cur_parent = parent.parent_id;
            } else {
                break;
            }
        }

        if matches!(
            sym.name.as_str(),
            "main" | "wmain" | "WinMain" | "wWinMain" | "DllMain"
        ) {
            return (true, false);
        }

        match sym.language.as_str() {
            "rust" => {
                if sym.signature.contains("extern ") {
                    return (true, false);
                }
                if cache.load(repo_root, sym.file_id, &sym.file_path) {
                    let (sym_exempt, sym_test) = cache.rust_attr(sym.file_id, sym.start_line);
                    if sym_exempt {
                        return (true, sym_test);
                    }
                    // Exempt methods inside attributed impl blocks (e.g. `#[pymethods]`,
                    // `#[wasm_bindgen]`, `#[napi]`).
                    if let Some(impl_line) = parent_impl_line {
                        let (impl_exempt, impl_test) = cache.rust_attr(sym.file_id, impl_line);
                        if impl_exempt {
                            return (true, impl_test);
                        }
                    }
                }
                (false, false)
            }
            "python" => {
                if sym.name.starts_with("test_") {
                    return (true, true);
                }
                if (sym.name.starts_with("__") && sym.name.ends_with("__"))
                    || has_non_trivial_python_decorator(&sym.signature)
                {
                    return (true, false);
                }
                (false, false)
            }
            "javascript" | "typescript" => {
                if sym.name == "constructor" {
                    return (true, false);
                }
                let exported_sig = is_js_ts_exported_sig(&sym.signature);
                let is_framework_export = matches!(
                    sym.name.as_str(),
                    "GET"
                        | "POST"
                        | "PUT"
                        | "PATCH"
                        | "DELETE"
                        | "HEAD"
                        | "OPTIONS"
                        | "ALL"
                        | "middleware"
                        | "loader"
                        | "action"
                        | "headers"
                        | "meta"
                        | "links"
                        | "getStaticProps"
                        | "getStaticPaths"
                        | "getServerSideProps"
                        | "generateMetadata"
                        | "generateStaticParams"
                );
                if is_framework_export || (exported_sig && is_js_ts_route_file(&sym.file_path)) {
                    return (true, false);
                }
                (false, false)
            }
            "cpp" => {
                if matches!(
                    sym.name.as_str(),
                    "TEST" | "TEST_F" | "TEST_P" | "TYPED_TEST" | "TEST_CASE"
                ) {
                    return (true, true);
                }
                if sym.name.starts_with('~')
                    || is_cpp_operator_overload(&sym.name)
                    || sym.signature.contains("extern \"C\"")
                    || [
                        "override",
                        "virtual",
                        "final",
                        "JNIEXPORT",
                        "dllexport",
                        "constructor",
                        "visibility",
                        "used",
                    ]
                    .iter()
                    .any(|w| has_word(&sym.signature, w))
                {
                    return (true, false);
                }
                if cache.load(repo_root, sym.file_id, &sym.file_path)
                    && cache.cpp_is_extern_c(sym.file_id, sym.start_line)
                {
                    return (true, false);
                }
                if sym.kind == SymbolKind::Method {
                    if let Some(pid) = sym.parent_id
                        && let Some(&pidx) = self.sym_by_id.get(&pid)
                    {
                        let parent = &self.symbols[pidx];
                        let tail = parent
                            .name
                            .rsplit_once("::")
                            .map(|(_, t)| t)
                            .unwrap_or(&parent.name);
                        if tail == sym.name {
                            return (true, false);
                        }
                    }
                    if let Some((owner, _)) = sym.qualified_name.rsplit_once("::") {
                        let owner_tail = owner.rsplit_once("::").map(|(_, t)| t).unwrap_or(owner);
                        if owner_tail == sym.name {
                            return (true, false);
                        }
                    }
                }
                (false, false)
            }
            "zig" => {
                if sym.signature.starts_with("test ") || sym.signature.starts_with("pub test ") {
                    return (true, true);
                }
                if sym.signature.starts_with("export ")
                    || sym.signature.starts_with("pub export ")
                    || sym.signature.starts_with("extern ")
                    || sym.signature.starts_with("pub extern ")
                {
                    return (true, false);
                }
                if sym.name == "build"
                    && (sym.file_path == "build.zig" || sym.file_path.ends_with("/build.zig"))
                {
                    return (true, false);
                }
                if sym.kind == SymbolKind::Method
                    && matches!(
                        sym.name.as_str(),
                        "format"
                            | "jsonParse"
                            | "jsonParseFromValue"
                            | "jsonStringify"
                            // `std.HashMap` / `std.ArrayHashMap` contexts
                            | "hash"
                            | "eql"
                    )
                {
                    return (true, false);
                }
                // Root overrides called by the standard library.
                if sym.name == "panic" && sym.signature.starts_with("pub ") {
                    return (true, false);
                }
                (false, false)
            }
            _ => (false, false),
        }
    }

    fn is_exported(&self, sym: &SymbolRecord) -> bool {
        // Nested local functions/methods are always internal.
        if self.enclosing_callable(sym).is_some() {
            return false;
        }

        match sym.language.as_str() {
            "rust" => {
                // Default methods on a `pub trait` are part of the crate's public API.
                if let Some(&pi) = sym.parent_id.and_then(|p| self.sym_by_id.get(&p))
                    && self.symbols[pi].kind == SymbolKind::Trait
                {
                    return self.symbols[pi].signature.starts_with("pub ");
                }
                if !sym.signature.starts_with("pub ") || is_rust_binary_file(&sym.file_path) {
                    return false;
                }
                if sym.kind == SymbolKind::Method
                    && let Some(pid) = sym.parent_id
                    && let Some(&pidx) = self.sym_by_id.get(&pid)
                {
                    let parent = &self.symbols[pidx];
                    if parent.kind == SymbolKind::Impl
                        && let Some(target_type) = parent.name.strip_prefix("impl ")
                        && let Some(non_pub_set) = self.non_pub_types_by_file.get(&sym.file_id)
                        && non_pub_set.contains(target_type.trim())
                    {
                        return false;
                    }
                }
                true
            }
            "javascript" | "typescript" => {
                if is_js_ts_exported_sig(&sym.signature) {
                    return true;
                }
                if sym.kind == SymbolKind::Method
                    && !sym.name.starts_with('#')
                    && !sym.signature.starts_with("private ")
                    && let Some(pid) = sym.parent_id
                    && let Some(&pidx) = self.sym_by_id.get(&pid)
                {
                    let parent = &self.symbols[pidx];
                    if parent.kind == SymbolKind::Class && parent.signature.starts_with("export ") {
                        return true;
                    }
                }
                false
            }
            "python" => !sym.name.starts_with('_'),
            "cpp" => {
                !sym.signature.starts_with("static ")
                    && (is_cpp_header(&sym.file_path)
                        || self.cpp_decl_qnames.contains(&sym.qualified_name)
                        || self.cpp_decl_names.contains(&sym.name))
            }
            "zig" => {
                if !sym.signature.starts_with("pub ") || is_zig_binary_file(&sym.file_path) {
                    return false;
                }
                if sym.kind == SymbolKind::Method
                    && let Some(pid) = sym.parent_id
                    && let Some(&pidx) = self.sym_by_id.get(&pid)
                {
                    let parent = &self.symbols[pidx];
                    if matches!(
                        parent.kind,
                        SymbolKind::Struct | SymbolKind::Enum | SymbolKind::Function
                    ) && !parent.signature.starts_with("pub ")
                    {
                        return false;
                    }
                }
                true
            }
            "wgsl" | "glsl" => false,
            _ => false,
        }
    }

    fn expand_constructors<'a>(
        &'a self,
        target_id: i64,
        out: &mut Vec<i64>,
        seen: &mut HashSet<&'a str>,
    ) {
        if let Some(&idx) = self.sym_by_id.get(&target_id) {
            let sym = &self.symbols[idx];
            if matches!(sym.kind, SymbolKind::Class | SymbolKind::Struct) {
                if let Some(ctors) = self.ctors_by_type_id.get(&sym.id) {
                    out.extend(ctors.iter().copied());
                }
                if seen.insert(sym.qualified_name.as_str())
                    && let Some(ctors) = self.ctors_by_type_qname.get(&sym.qualified_name)
                {
                    for &cid in ctors {
                        if let Some(&cidx) = self.sym_by_id.get(&cid)
                            && languages_compatible(&sym.language, &self.symbols[cidx].language)
                        {
                            out.push(cid);
                        }
                    }
                }
            }
        }
    }

    fn matching_target_indices(&self, dst_name: &str, src_lang: &str) -> Vec<usize> {
        let mut seen: HashSet<usize> = HashSet::new();
        let mut out: Vec<usize> = Vec::new();
        let mut push_bucket = |bucket: Option<&Vec<usize>>| {
            if let Some(list) = bucket {
                for &idx in list {
                    if languages_compatible(src_lang, &self.symbols[idx].language)
                        && seen.insert(idx)
                    {
                        out.push(idx);
                    }
                }
            }
        };

        push_bucket(self.syms_by_qname.get(dst_name));
        push_bucket(self.syms_by_name.get(dst_name));
        if let Some((_, tail)) = dst_name.rsplit_once("::") {
            push_bucket(self.syms_by_name.get(tail));
            push_bucket(self.syms_by_tail.get(tail));
        }
        out
    }

    fn node_file_id(&self, node: NodeRef) -> Option<i64> {
        match node {
            NodeRef::Sym(id) => self.sym_by_id.get(&id).map(|&idx| self.symbols[idx].file_id),
            NodeRef::FileTop(fid) => Some(fid),
            NodeRef::Hub(_) => None,
        }
    }
}

struct UnusedItem {
    sym_idx: usize,
    is_exported: bool,
    lines: u32,
}

pub fn cmd_dead(
    db: &Database,
    repo_root: &Path,
    from: &[String],
    lang: Option<Language>,
    include_exported: bool,
    limit: usize,
) -> Result<String> {
    let limit = limit.clamp(1, 500);
    // Held until the end: `--from` entries are resolved later and must match these ids.
    let _snapshot = db.read_snapshot()?;
    let files_map = db.get_all_files()?;
    let symbols = db.all_symbols()?;
    let edges = db.all_edges_compact()?;

    let idx = DeadIndex::build(files_map, symbols);
    let mut cache = FileCache::new();

    // Classify symbols: Layer 1 (candidates), Layer 2 (exempt/test), visibility (exported).
    let n_syms = idx.symbols.len();
    let mut is_candidate = vec![false; n_syms];
    let mut is_exempt = vec![false; n_syms];
    let mut is_test_sym = vec![false; n_syms];
    let mut is_exported = vec![false; n_syms];
    let mut file_has_exempt_or_shader: HashSet<i64> = HashSet::new();
    let mut file_has_exported_candidate: HashSet<i64> = HashSet::new();

    for (i, sym) in idx.symbols.iter().enumerate() {
        let (exempt, is_test) = idx.is_exempt(sym, repo_root, &mut cache);
        is_exempt[i] = exempt;
        is_test_sym[i] = is_test;
        if exempt || sym.kind == SymbolKind::ShaderStage {
            file_has_exempt_or_shader.insert(sym.file_id);
        }
        if matches!(sym.kind, SymbolKind::Function | SymbolKind::Method) && !sym.is_declaration {
            is_candidate[i] = true;
            let exported = idx.is_exported(sym);
            is_exported[i] = exported;
            if exported && !exempt {
                file_has_exported_candidate.insert(sym.file_id);
            }
        }
    }

    // Track any indexed files that were skipped during indexing (e.g. >2 MiB or non-UTF-8).
    for meta in idx.files_by_id.values() {
        if meta.line_count == 0 && meta.size_bytes > 0 {
            let _ = cache.load(repo_root, meta.id, &meta.path);
        }
    }

    // Layer 3: May-reach graph using shared hubs for homonyms + include graph.
    let mut hubs = HubTable::new();
    let mut may_call_out: HashMap<NodeRef, Vec<NodeRef>> = HashMap::new();
    let mut call_hub_cache: HashMap<(LangGroup, String), CachedTarget> = HashMap::new();
    let mut exact_hub_cache: HashMap<i64, CachedTarget> = HashMap::new();
    let mut includes_out: HashMap<NodeRef, HashSet<i64>> = HashMap::new();
    let mut includes_from_file_top: HashMap<i64, HashSet<i64>> = HashMap::new();
    let mut file_has_incoming_include: HashSet<i64> = HashSet::new();

    for e in &edges {
        let src_node = match e.src_symbol_id {
            Some(sid) => idx.owner_node(sid, e.src_file_id),
            None => NodeRef::FileTop(e.src_file_id),
        };
        match e.kind {
            EdgeKind::IncludesFile => {
                if let Some(dst_fid) = e.dst_file_id {
                    includes_out.entry(src_node).or_default().insert(dst_fid);
                    if src_node == NodeRef::FileTop(e.src_file_id) {
                        includes_from_file_top
                            .entry(e.src_file_id)
                            .or_default()
                            .insert(dst_fid);
                    }
                    if dst_fid != e.src_file_id {
                        file_has_incoming_include.insert(dst_fid);
                    }
                }
            }
            EdgeKind::Calls | EdgeKind::ReadsUniform => {
                let src_lang = idx
                    .files_by_id
                    .get(&e.src_file_id)
                    .map(|f| f.language.as_str())
                    .unwrap_or("");
                let dst_ref = if matches!(e.confidence, Confidence::Exact | Confidence::Local)
                    && let Some(dst_id) = e.dst_symbol_id
                    && e.dst_name.contains("::")
                {
                    *exact_hub_cache.entry(dst_id).or_insert_with(|| {
                        let mut targets = vec![dst_id];
                        idx.expand_constructors(dst_id, &mut targets, &mut HashSet::new());
                        if targets.len() == 1 {
                            CachedTarget::One(targets[0])
                        } else {
                            CachedTarget::Hub(hubs.alloc(targets))
                        }
                    })
                } else {
                    let lg = LangGroup::from_lang(src_lang);
                    let key = (lg, e.dst_name.clone());
                    if let Some(&cached) = call_hub_cache.get(&key) {
                        cached
                    } else {
                        let mut targets: Vec<i64> = Vec::new();
                        let mut seen: HashSet<&str> = HashSet::new();
                        if matches!(e.confidence, Confidence::Exact | Confidence::Local)
                            && let Some(dst_id) = e.dst_symbol_id
                        {
                            targets.push(dst_id);
                            idx.expand_constructors(dst_id, &mut targets, &mut seen);
                        }
                        for tidx in idx.matching_target_indices(&e.dst_name, src_lang) {
                            let tid = idx.symbols[tidx].id;
                            targets.push(tid);
                            idx.expand_constructors(tid, &mut targets, &mut seen);
                        }
                        targets.sort_unstable();
                        targets.dedup();
                        let res = match targets.len() {
                            0 => CachedTarget::None,
                            1 => CachedTarget::One(targets[0]),
                            _ => CachedTarget::Hub(hubs.alloc(targets)),
                        };
                        call_hub_cache.insert(key, res);
                        res
                    }
                };

                match dst_ref {
                    CachedTarget::None => {}
                    CachedTarget::One(tid) => {
                        may_call_out
                            .entry(src_node)
                            .or_default()
                            .push(NodeRef::Sym(tid));
                    }
                    CachedTarget::Hub(hid) => {
                        hubs.record_source(hid, src_node, Some(e.src_file_id));
                        may_call_out
                            .entry(src_node)
                            .or_default()
                            .push(NodeRef::Hub(hid));
                    }
                }
            }
            _ => {}
        }
    }

    for list in may_call_out.values_mut() {
        list.sort_unstable();
        list.dedup();
    }

    // Track token cache for Layer 4 so each file is read/parsed at most once.
    let mut token_cache: HashMap<i64, Vec<FilteredToken>> = HashMap::new();
    let mut scanned_files: HashSet<i64> = HashSet::new();

    let mut unused_items: Vec<UnusedItem> = Vec::new();
    let mut hidden_exported_count = 0usize;
    let mut unref_file_ids: Vec<i64> = Vec::new();
    let mut entry_labels: Vec<String> = Vec::new();
    let is_reachability = !from.is_empty();

    if !is_reachability {
        // Mode A: Orphan mode
        let mut wanted_names: HashSet<&str> = HashSet::new();
        let mut wanted_langs: HashSet<&str> = HashSet::new();
        let mut cand_indices: Vec<usize> = Vec::new();

        for (i, sym) in idx.symbols.iter().enumerate() {
            if is_candidate[i] && !is_exempt[i] {
                wanted_names.insert(sym.name.as_str());
                wanted_langs.insert(sym.language.as_str());
                cand_indices.push(i);
            }
        }

        let virtual_out = scan_virtual_edges(
            &idx,
            repo_root,
            &mut cache,
            &mut token_cache,
            &mut scanned_files,
            &mut hubs,
            &wanted_names,
            &wanted_langs,
            &cand_indices,
        );

        // Compute external incoming edges for exported symbols and external file incoming edges
        // in O(E + H + sum(|hub_targets|)).
        let mut external_sym_incoming: HashSet<i64> = HashSet::new();
        let mut file_has_external_sym_incoming: HashSet<i64> = HashSet::new();

        for graph in [&may_call_out, &virtual_out] {
            for (&src, targets) in graph {
                let src_fid = idx.node_file_id(src);
                for &dst in targets {
                    if let NodeRef::Sym(dst_id) = dst {
                        if src != NodeRef::Sym(dst_id) {
                            external_sym_incoming.insert(dst_id);
                        }
                        if let Some(&didx) = idx.sym_by_id.get(&dst_id) {
                            let dst_fid = idx.symbols[didx].file_id;
                            if src_fid != Some(dst_fid) {
                                file_has_external_sym_incoming.insert(dst_fid);
                            }
                        }
                    }
                }
            }
        }

        for (hid, targets) in hubs.targets.iter().enumerate() {
            let src_state = hubs.sources[hid];
            let src_file_state = hubs.source_files[hid];
            if matches!(src_state, HubSources::None) {
                continue;
            }
            for &dst_id in targets {
                match src_state {
                    HubSources::Many => {
                        external_sym_incoming.insert(dst_id);
                    }
                    HubSources::One(src) if src != NodeRef::Sym(dst_id) => {
                        external_sym_incoming.insert(dst_id);
                    }
                    _ => {}
                }
                if let Some(&didx) = idx.sym_by_id.get(&dst_id) {
                    let dst_fid = idx.symbols[didx].file_id;
                    match src_file_state {
                        HubSourceFiles::Many => {
                            file_has_external_sym_incoming.insert(dst_fid);
                        }
                        HubSourceFiles::One(sfid) if sfid != dst_fid => {
                            file_has_external_sym_incoming.insert(dst_fid);
                        }
                        _ => {}
                    }
                }
            }
        }

        // Live roots for internal liveness propagation.
        let mut visited: HashSet<NodeRef> = HashSet::new();
        let mut live_syms: HashSet<i64> = HashSet::new();
        let mut queue: VecDeque<NodeRef> = VecDeque::new();

        for (i, sym) in idx.symbols.iter().enumerate() {
            if is_exempt[i] || sym.kind == SymbolKind::ShaderStage || is_exported[i] {
                let node = NodeRef::Sym(sym.id);
                if visited.insert(node) {
                    live_syms.insert(sym.id);
                    queue.push_back(node);
                }
            }
        }
        for (&fid, meta) in &idx.files_by_id {
            if !is_test_file(&meta.path) {
                let node = NodeRef::FileTop(fid);
                if visited.insert(node) {
                    queue.push_back(node);
                }
            }
        }

        bfs_propagate(
            &may_call_out,
            &virtual_out,
            &hubs,
            &mut visited,
            &mut live_syms,
            &mut queue,
        );

        for (i, sym) in idx.symbols.iter().enumerate() {
            if !is_candidate[i] || is_exempt[i] {
                continue;
            }
            if cache.unscanned_files.contains(&sym.file_id) {
                continue;
            }
            if lang.is_some_and(|l| l.as_str() != sym.language) {
                continue;
            }
            let lines = sym.end_line.saturating_sub(sym.start_line).saturating_add(1);
            if !is_exported[i] {
                if !live_syms.contains(&sym.id) {
                    unused_items.push(UnusedItem {
                        sym_idx: i,
                        is_exported: false,
                        lines,
                    });
                }
            } else if !external_sym_incoming.contains(&sym.id) {
                if include_exported {
                    unused_items.push(UnusedItem {
                        sym_idx: i,
                        is_exported: true,
                        lines,
                    });
                } else {
                    hidden_exported_count += 1;
                }
            }
        }

        for (&fid, meta) in &idx.files_by_id {
            if lang.is_some_and(|l| l.as_str() != meta.language) {
                continue;
            }
            if cache.unscanned_files.contains(&fid) {
                continue;
            }
            if is_special_or_entry_file(&meta.path) {
                continue;
            }
            if file_has_incoming_include.contains(&fid)
                || file_has_external_sym_incoming.contains(&fid)
                || file_has_exempt_or_shader.contains(&fid)
                || (!include_exported && file_has_exported_candidate.contains(&fid))
            {
                continue;
            }
            unref_file_ids.push(fid);
        }
    } else {
        // Mode B: Reachability / tree-shaking mode
        let mut visited_nodes: HashSet<NodeRef> = HashSet::new();
        let mut reachable_syms: HashSet<i64> = HashSet::new();
        let mut reachable_files: HashSet<i64> = HashSet::new();
        let mut queue: VecDeque<NodeRef> = VecDeque::new();

        let mark_file_reachable = |start_fid: i64,
                                   rf: &mut HashSet<i64>,
                                   rs: &mut HashSet<i64>,
                                   vn: &mut HashSet<NodeRef>,
                                   q: &mut VecDeque<NodeRef>| {
            let mut fqueue = VecDeque::new();
            if rf.insert(start_fid) {
                fqueue.push_back(start_fid);
            }
            while let Some(fid) = fqueue.pop_front() {
                let ft = NodeRef::FileTop(fid);
                if vn.insert(ft) {
                    q.push_back(ft);
                }
                // Activate implicitly executed code in reached files (Drop/Display, Python
                // dunders, C++ ctors/override, WGSL shaders, etc.), excluding tests & `main`.
                if let Some(sids) = idx.syms_by_file.get(&fid) {
                    for &sidx in sids {
                        let sym = &idx.symbols[sidx];
                        let is_implicit = (sym.kind == SymbolKind::ShaderStage
                            || ((is_exempt[sidx] || sym.signature.starts_with("export default"))
                                && sym.name != "main"))
                            && !is_test_sym[sidx];
                        if is_implicit {
                            rs.insert(sym.id);
                            let sn = NodeRef::Sym(sym.id);
                            if vn.insert(sn) {
                                q.push_back(sn);
                            }
                        }
                    }
                }
                if let Some(inc_fids) = includes_from_file_top.get(&fid) {
                    for &dst_fid in inc_fids {
                        if rf.insert(dst_fid) {
                            fqueue.push_back(dst_fid);
                        }
                    }
                }
            }
        };

        for entry in from {
            let matched_files = db.find_files_matching(entry)?;
            let treat_as_file = matched_files.len() == 1
                && (entry.contains('/')
                    || entry.contains('.')
                    || resolve_target(db, entry).is_err());
            if treat_as_file {
                let f = &matched_files[0];
                entry_labels.push(sanitize_inline(&f.path));
                mark_file_reachable(
                    f.id,
                    &mut reachable_files,
                    &mut reachable_syms,
                    &mut visited_nodes,
                    &mut queue,
                );
                if let Some(sids) = idx.syms_by_file.get(&f.id) {
                    for &sidx in sids {
                        let sid = idx.symbols[sidx].id;
                        reachable_syms.insert(sid);
                        let sn = NodeRef::Sym(sid);
                        if visited_nodes.insert(sn) {
                            queue.push_back(sn);
                        }
                    }
                }
            } else {
                let sym = resolve_target(db, entry)?;
                entry_labels.push(sanitize_inline(&sym.qualified_name));
                reachable_syms.insert(sym.id);
                mark_file_reachable(
                    sym.file_id,
                    &mut reachable_files,
                    &mut reachable_syms,
                    &mut visited_nodes,
                    &mut queue,
                );
                let sn = NodeRef::Sym(sym.id);
                if visited_nodes.insert(sn) {
                    queue.push_back(sn);
                }
            }
        }

        let mut virtual_out: HashMap<NodeRef, Vec<NodeRef>> = HashMap::new();
        let mut did_disk_scan = false;

        loop {
            while let Some(node) = queue.pop_front() {
                if let Some(fid) = idx.node_file_id(node) {
                    mark_file_reachable(
                        fid,
                        &mut reachable_files,
                        &mut reachable_syms,
                        &mut visited_nodes,
                        &mut queue,
                    );
                }
                match node {
                    NodeRef::Sym(sid) => {
                        reachable_syms.insert(sid);
                    }
                    NodeRef::Hub(hid) => {
                        for &tid in &hubs.targets[hid as usize] {
                            let tn = NodeRef::Sym(tid);
                            if visited_nodes.insert(tn) {
                                reachable_syms.insert(tid);
                                queue.push_back(tn);
                            }
                        }
                        continue;
                    }
                    NodeRef::FileTop(_) => {}
                }

                for graph in [&may_call_out, &virtual_out] {
                    if let Some(targets) = graph.get(&node) {
                        for &dst in targets {
                            if visited_nodes.insert(dst) {
                                if let NodeRef::Sym(tid) = dst {
                                    reachable_syms.insert(tid);
                                }
                                queue.push_back(dst);
                            }
                        }
                    }
                }

                if let Some(inc_fids) = includes_out.get(&node) {
                    for &dst_fid in inc_fids {
                        mark_file_reachable(
                            dst_fid,
                            &mut reachable_files,
                            &mut reachable_syms,
                            &mut visited_nodes,
                            &mut queue,
                        );
                    }
                }
            }

            if did_disk_scan {
                break;
            }
            did_disk_scan = true;

            let mut wanted_names: HashSet<&str> = HashSet::new();
            let mut wanted_langs: HashSet<&str> = HashSet::new();
            let mut cand_indices: Vec<usize> = Vec::new();

            for (i, sym) in idx.symbols.iter().enumerate() {
                if is_candidate[i] && !is_exempt[i] && !reachable_syms.contains(&sym.id) {
                    wanted_names.insert(sym.name.as_str());
                    wanted_langs.insert(sym.language.as_str());
                    cand_indices.push(i);
                }
            }
            if wanted_names.is_empty() {
                break;
            }

            virtual_out = scan_virtual_edges(
                &idx,
                repo_root,
                &mut cache,
                &mut token_cache,
                &mut scanned_files,
                &mut hubs,
                &wanted_names,
                &wanted_langs,
                &cand_indices,
            );

            let mut added = false;
            for (&src, targets) in &virtual_out {
                if visited_nodes.contains(&src) {
                    for &dst in targets {
                        if visited_nodes.insert(dst) {
                            if let NodeRef::Sym(tid) = dst {
                                reachable_syms.insert(tid);
                            }
                            queue.push_back(dst);
                            added = true;
                        }
                    }
                }
            }
            if !added {
                break;
            }
        }

        for (i, sym) in idx.symbols.iter().enumerate() {
            if !is_candidate[i] || is_exempt[i] || reachable_syms.contains(&sym.id) {
                continue;
            }
            if cache.unscanned_files.contains(&sym.file_id) {
                continue;
            }
            if lang.is_some_and(|l| l.as_str() != sym.language) {
                continue;
            }
            let lines = sym.end_line.saturating_sub(sym.start_line).saturating_add(1);
            unused_items.push(UnusedItem {
                sym_idx: i,
                is_exported: is_exported[i],
                lines,
            });
        }

        for (&fid, meta) in &idx.files_by_id {
            if lang.is_some_and(|l| l.as_str() != meta.language) {
                continue;
            }
            if cache.unscanned_files.contains(&fid) {
                continue;
            }
            if is_special_or_entry_file(&meta.path) {
                continue;
            }
            if reachable_files.contains(&fid) {
                continue;
            }
            unref_file_ids.push(fid);
        }
    }

    // Sort unused symbols: high before medium, then line span DESC, then file path ASC, start_line ASC.
    unused_items.sort_by(|a, b| {
        let sa = &idx.symbols[a.sym_idx];
        let sb = &idx.symbols[b.sym_idx];
        a.is_exported
            .cmp(&b.is_exported)
            .then_with(|| b.lines.cmp(&a.lines))
            .then_with(|| sa.file_path.cmp(&sb.file_path))
            .then_with(|| sa.start_line.cmp(&sb.start_line))
    });

    unref_file_ids.sort_by(|a, b| {
        let pa = idx.files_by_id.get(a).map(|f| f.path.as_str()).unwrap_or("");
        let pb = idx.files_by_id.get(b).map(|f| f.path.as_str()).unwrap_or("");
        pa.cmp(pb)
    });

    let high_count = unused_items.iter().filter(|u| !u.is_exported).count();
    let med_count = unused_items.len() - high_count;

    let mut out = String::new();
    let mode_desc = if !is_reachability {
        "orphan mode".to_string()
    } else {
        format!("reachability from {}", entry_labels.join(", "))
    };
    match lang {
        Some(l) => {
            let _ = writeln!(out, "Dead code ({mode_desc}, lang={}):", l.as_str());
        }
        None => {
            let _ = writeln!(out, "Dead code ({mode_desc}):");
        }
    }

    if unused_items.is_empty() {
        out.push_str("  (none)\n");
    } else {
        for item in unused_items.iter().take(limit) {
            let sym = &idx.symbols[item.sym_idx];
            let severity = if item.is_exported { "medium" } else { "high" };
            let exported_tag = if item.is_exported { " [exported]" } else { "" };
            let _ = writeln!(
                out,
                "  #{} | {} | {:<6} | {}:L{}-L{} ({}L) | {}{}",
                sym.id,
                severity,
                sym.kind.as_str(),
                sanitize_inline(&sym.file_path),
                sym.start_line,
                sym.end_line,
                item.lines,
                sanitize_inline(&sym.qualified_name),
                exported_tag
            );
        }
        if unused_items.len() > limit {
            let _ = writeln!(
                out,
                "  ... (+{} more; re-run with higher --limit)",
                unused_items.len() - limit
            );
        }
    }

    if !is_reachability && !include_exported && hidden_exported_count > 0 {
        let _ = writeln!(
            out,
            "  ({hidden_exported_count} exported symbol(s) hidden; re-run with --include-exported to show)"
        );
    }

    let file_word = if is_reachability {
        "unreachable"
    } else {
        "unreferenced"
    };
    if !unref_file_ids.is_empty() {
        let file_limit = limit.min(20);
        let heading = if is_reachability {
            "Unreachable files:"
        } else {
            "Unreferenced files:"
        };
        let _ = writeln!(out, "\n{heading}");
        for &fid in unref_file_ids.iter().take(file_limit) {
            if let Some(meta) = idx.files_by_id.get(&fid) {
                let _ = writeln!(
                    out,
                    "  {} ({}, {}L)",
                    sanitize_inline(&meta.path),
                    sanitize_inline(&meta.language),
                    meta.line_count
                );
            }
        }
        if unref_file_ids.len() > file_limit {
            let _ = writeln!(out, "  ... (+{} more)", unref_file_ids.len() - file_limit);
        }
    }

    if !cache.unscanned_files.is_empty() {
        let mut names: Vec<String> = cache
            .unscanned_files
            .iter()
            .filter_map(|fid| {
                idx.files_by_id
                    .get(fid)
                    .map(|m| sanitize_inline(&m.path))
            })
            .collect();
        names.sort();
        let sample = if names.len() <= 3 {
            names.join(", ")
        } else {
            format!("{}, +{} more", names[..3].join(", "), names.len() - 3)
        };
        let _ = writeln!(
            out,
            "\nWarning: {} indexed file(s) could not be scanned ({sample}); callers inside them (and in .gitignored/unindexed files) are not visible and may cause false positives.",
            cache.unscanned_files.len()
        );
    }

    let _ = write!(
        out,
        "\nSummary: {} unused symbol(s) ({high_count} high, {med_count} medium), {} {file_word} file(s)",
        unused_items.len(),
        unref_file_ids.len()
    );

    Ok(out)
}

fn bfs_propagate(
    may_call_out: &HashMap<NodeRef, Vec<NodeRef>>,
    virtual_out: &HashMap<NodeRef, Vec<NodeRef>>,
    hubs: &HubTable,
    visited: &mut HashSet<NodeRef>,
    live_syms: &mut HashSet<i64>,
    queue: &mut VecDeque<NodeRef>,
) {
    while let Some(node) = queue.pop_front() {
        if let NodeRef::Hub(hid) = node {
            for &tid in &hubs.targets[hid as usize] {
                let dst = NodeRef::Sym(tid);
                if visited.insert(dst) {
                    live_syms.insert(tid);
                    queue.push_back(dst);
                }
            }
            continue;
        }
        for graph in [may_call_out, virtual_out] {
            if let Some(targets) = graph.get(&node) {
                for &dst in targets {
                    if visited.insert(dst) {
                        if let NodeRef::Sym(tid) = dst {
                            live_syms.insert(tid);
                        }
                        queue.push_back(dst);
                    }
                }
            }
        }
    }
}

enum CandBucket {
    Single(usize),
    Hub { hub_id: u32, members: HashSet<i64> },
}

#[allow(clippy::too_many_arguments)]
fn scan_virtual_edges(
    idx: &DeadIndex,
    repo_root: &Path,
    cache: &mut FileCache,
    token_cache: &mut HashMap<i64, Vec<FilteredToken>>,
    scanned_files: &mut HashSet<i64>,
    hubs: &mut HubTable,
    wanted_names: &HashSet<&str>,
    wanted_langs: &HashSet<&str>,
    cand_indices: &[usize],
) -> HashMap<NodeRef, Vec<NodeRef>> {
    let mut virtual_out: HashMap<NodeRef, Vec<NodeRef>> = HashMap::new();
    if wanted_names.is_empty() || cand_indices.is_empty() {
        return virtual_out;
    }

    // Partition candidates into nested-local (scoped to enclosing callable) vs top-level/class
    // grouped into O(1) hub buckets per (LangGroup, name).
    let mut nested_by_parent: HashMap<(i64, &str), Vec<usize>> = HashMap::new();
    let mut top_lists: HashMap<(LangGroup, &str), Vec<usize>> = HashMap::new();

    for &cidx in cand_indices {
        let cand = &idx.symbols[cidx];
        if let Some(parent_fn) = idx.enclosing_callable(cand) {
            nested_by_parent
                .entry((parent_fn.id, cand.name.as_str()))
                .or_default()
                .push(cidx);
        } else {
            top_lists
                .entry((LangGroup::from_lang(&cand.language), cand.name.as_str()))
                .or_default()
                .push(cidx);
        }
    }

    let mut make_bucket = |list: Vec<usize>| {
        if list.len() == 1 {
            CandBucket::Single(list[0])
        } else {
            let targets: Vec<i64> = list.iter().map(|&c| idx.symbols[c].id).collect();
            let members: HashSet<i64> = targets.iter().copied().collect();
            CandBucket::Hub {
                hub_id: hubs.alloc(targets),
                members,
            }
        }
    };
    // One-line code: several symbols share the span, so the owner is unknown.
    let mut nested_in_file: HashMap<(i64, &str), Vec<usize>> = HashMap::new();
    for (&(_, name), list) in &nested_by_parent {
        for &c in list {
            nested_in_file
                .entry((idx.symbols[c].file_id, name))
                .or_default()
                .push(c);
        }
    }
    let top_buckets: HashMap<(LangGroup, &str), CandBucket> =
        top_lists.into_iter().map(|(k, l)| (k, make_bucket(l))).collect();
    let nested_buckets: HashMap<(i64, &str), CandBucket> = nested_by_parent
        .into_iter()
        .map(|(k, l)| (k, make_bucket(l)))
        .collect();
    let nested_file_buckets: HashMap<(i64, &str), CandBucket> = nested_in_file
        .into_iter()
        .map(|(k, l)| (k, make_bucket(l)))
        .collect();

    let want_wgsl = wanted_langs.contains("wgsl");
    let want_glsl = wanted_langs.contains("glsl");
    let mut file_ids: Vec<i64> = idx
        .files_by_id
        .values()
        .filter(|meta| {
            let fl = meta.language.as_str();
            wanted_langs.iter().any(|&wl| languages_compatible(fl, wl))
                || ((want_wgsl || want_glsl) && matches!(fl, "rust" | "cpp" | "zig"))
        })
        .map(|meta| meta.id)
        .collect();
    file_ids.sort_unstable();

    for fid in file_ids {
        let Some(meta) = idx.files_by_id.get(&fid) else {
            continue;
        };
        if !scanned_files.contains(&fid) {
            scanned_files.insert(fid);
            if cache.load(repo_root, fid, &meta.path)
                && let Some((content, _)) = cache.get(fid)
            {
                let raw_hits = scan_raw_tokens(content, &meta.language, wanted_names);
                // Deterministic comment stripping: every file within tree-sitter's parse limit
                // gets comment-filtered regardless of file count or ordering. Oversized files
                // (>2 MiB, up to 16 MiB) keep raw hits conservatively to avoid parse stalls.
                let filtered = if !raw_hits.is_empty()
                    && content.len() <= crate::scanner::MAX_FILE_BYTES as usize
                    && meta.line_count > 0
                {
                    strip_comment_hits(raw_hits, content, &meta.language, &meta.path)
                } else {
                    raw_hits
                        .into_iter()
                        .map(|h| FilteredToken {
                            line: h.line,
                            ident: h.ident,
                        })
                        .collect()
                };
                if !filtered.is_empty() {
                    token_cache.insert(fid, filtered);
                }
            }
        }

        let Some(tokens) = token_cache.get(&fid) else {
            continue;
        };
        let file_lang = meta.language.as_str();
        let file_lg = LangGroup::from_lang(file_lang);
        let spans = idx
            .collapsed_spans_by_file
            .get(&fid)
            .map(Vec::as_slice)
            .unwrap_or(&[]);

        // Amortized O(1) per-token nesting stack (tokens and spans are sorted by line).
        let mut defs_seen: HashSet<i64> = HashSet::new();
        let mut defs_seen_multi: HashSet<i64> = HashSet::new();
        let mut span_cursor = 0usize;
        let mut active_stack: Vec<&CollapsedSpan> = Vec::new();

        for tok in tokens {
            while let Some(top) = active_stack.last() {
                if top.end_line < tok.line {
                    active_stack.pop();
                } else {
                    break;
                }
            }
            while span_cursor < spans.len() && spans[span_cursor].start_line <= tok.line {
                let sp = &spans[span_cursor];
                span_cursor += 1;
                if sp.end_line < tok.line {
                    continue;
                }
                while let Some(top) = active_stack.last() {
                    if top.end_line < sp.end_line {
                        active_stack.pop();
                    } else {
                        break;
                    }
                }
                active_stack.push(sp);
            }

            let innermost = active_stack.last().copied();
            let (raw_sym_id, src_node) = match innermost.map(|s| &s.owner) {
                Some(SpanOwner::Single { sym_id, .. }) => {
                    (Some(*sym_id), idx.owner_node(*sym_id, fid))
                }
                _ => (None, NodeRef::FileTop(fid)),
            };

            // The first occurrence of a symbol's own name inside its span is its definition.
            let is_definition = raw_sym_id.is_some_and(|sid| {
                idx.sym_by_id
                    .get(&sid)
                    .is_some_and(|&i| idx.symbols[i].name == tok.ident)
                    && defs_seen.insert(sid)
            });

            let mut apply_bucket = |bucket: &CandBucket| match bucket {
                CandBucket::Single(cidx) => {
                    let cand = &idx.symbols[*cidx];
                    let own_body = match raw_sym_id {
                        Some(_) => tok.line >= cand.start_line && tok.line <= cand.end_line,
                        // One-line code: only skip the definition token itself.
                        None => {
                            tok.line >= cand.start_line
                                && tok.line <= cand.end_line
                                && (cand.start_line != cand.end_line
                                    || defs_seen_multi.insert(cand.id))
                        }
                    };
                    if fid == cand.file_id && own_body {
                        return;
                    }
                    virtual_out
                        .entry(src_node)
                        .or_default()
                        .push(NodeRef::Sym(cand.id));
                }
                CandBucket::Hub { hub_id, members } => {
                    if let Some(sid) = raw_sym_id
                        && is_definition
                        && members.contains(&sid)
                    {
                        return;
                    }
                    if let Some(SpanOwner::Multi {
                        all_same_name: Some(name),
                    }) = innermost.map(|s| &s.owner)
                        && name == &tok.ident
                    {
                        return;
                    }
                    hubs.record_source(*hub_id, src_node, Some(fid));
                    virtual_out
                        .entry(src_node)
                        .or_default()
                        .push(NodeRef::Hub(*hub_id));
                }
            };

            if let Some(bucket) = top_buckets.get(&(file_lg, tok.ident.as_str())) {
                apply_bucket(bucket);
            }
            if matches!(file_lg, LangGroup::Rust | LangGroup::Cpp | LangGroup::Zig) {
                if let Some(bucket) = top_buckets.get(&(LangGroup::Wgsl, tok.ident.as_str())) {
                    apply_bucket(bucket);
                }
                if let Some(bucket) = top_buckets.get(&(LangGroup::Glsl, tok.ident.as_str())) {
                    apply_bucket(bucket);
                }
            }

            // Nested local candidates can only be rescued inside their enclosing callable,
            // including from sibling closures/functions nested in it.
            if let NodeRef::Sym(start) = src_node {
                let mut cur = Some(start);
                for _ in 0..MAX_PARENT_HOPS {
                    let Some(enc_id) = cur else { break };
                    if let Some(bucket) = nested_buckets.get(&(enc_id, tok.ident.as_str())) {
                        apply_bucket(bucket);
                    }
                    cur = idx
                        .sym_by_id
                        .get(&enc_id)
                        .and_then(|&i| idx.enclosing_callable(&idx.symbols[i]))
                        .map(|p| p.id);
                }
            } else if matches!(innermost.map(|s| &s.owner), Some(SpanOwner::Multi { .. }))
                && let Some(bucket) = nested_file_buckets.get(&(fid, tok.ident.as_str()))
            {
                apply_bucket(bucket);
            }
        }
    }

    for list in virtual_out.values_mut() {
        list.sort_unstable();
        list.dedup();
    }

    virtual_out
}

fn is_ident_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_' || c == '$'
}

fn scan_raw_tokens(source: &str, lang: &str, wanted: &HashSet<&str>) -> Vec<RawTokenHit> {
    let is_rust = lang == "rust";
    let is_js_ts = matches!(lang, "javascript" | "typescript");
    let mut hits = Vec::new();
    let mut line: u32 = 1;
    let mut iter = source.char_indices().peekable();

    while let Some((start, ch)) = iter.next() {
        if ch == '\n' {
            line += 1;
            continue;
        }
        // JS/TS private class fields/methods (`this.#secret`).
        if is_js_ts && ch == '#' && iter.peek().is_some_and(|&(_, c)| is_ident_char(c)) {
            let mut end = start + ch.len_utf8();
            while let Some(&(idx, nch)) = iter.peek() {
                if is_ident_char(nch) {
                    end = idx + nch.len_utf8();
                    iter.next();
                } else {
                    break;
                }
            }
            let ident = &source[start..end];
            if wanted.contains(ident) {
                hits.push(RawTokenHit {
                    start_byte: start,
                    end_byte: end,
                    line,
                    ident: ident.to_string(),
                });
            }
            continue;
        }
        if is_ident_char(ch) {
            let mut end = start + ch.len_utf8();
            while let Some(&(idx, nch)) = iter.peek() {
                if is_ident_char(nch) {
                    end = idx + nch.len_utf8();
                    iter.next();
                } else {
                    break;
                }
            }
            let raw_slice = &source[start..end];
            let (hit_start, hit_end, ident) =
                if is_rust && raw_slice == "r" && iter.peek().is_some_and(|&(_, c)| c == '#') {
                    iter.next(); // consume '#'
                    let mut r_end = end + 1;
                    while let Some(&(idx, nch)) = iter.peek() {
                        if is_ident_char(nch) {
                            r_end = idx + nch.len_utf8();
                            iter.next();
                        } else {
                            break;
                        }
                    }
                    if r_end > end + 1 {
                        let full = &source[start..r_end];
                        (start, r_end, full.strip_prefix("r#").unwrap_or(full))
                    } else {
                        (start, end, raw_slice)
                    }
                } else {
                    (start, end, raw_slice)
                };

            if wanted.contains(ident) {
                hits.push(RawTokenHit {
                    start_byte: hit_start,
                    end_byte: hit_end,
                    line,
                    ident: ident.to_string(),
                });
            }
        }
    }

    hits
}

fn tree_sitter_language(lang: &str, path: &str) -> Option<tree_sitter::Language> {
    match lang {
        "rust" => Some(tree_sitter_rust::LANGUAGE.into()),
        "wgsl" => Some(tree_sitter_wgsl_bevy::LANGUAGE.into()),
        "glsl" => Some(tree_sitter_glsl::LANGUAGE_GLSL.into()),
        "python" => Some(tree_sitter_python::LANGUAGE.into()),
        "cpp" => Some(tree_sitter_cpp::LANGUAGE.into()),
        "javascript" => Some(tree_sitter_javascript::LANGUAGE.into()),
        "typescript" => {
            let is_tsx = path
                .rsplit_once('.')
                .is_some_and(|(_, ext)| ext.eq_ignore_ascii_case("tsx"));
            if is_tsx {
                Some(tree_sitter_typescript::LANGUAGE_TSX.into())
            } else {
                Some(tree_sitter_typescript::LANGUAGE_TYPESCRIPT.into())
            }
        }
        "zig" => Some(tree_sitter_zig::LANGUAGE.into()),
        _ => None,
    }
}

fn strip_comment_hits(
    raw_hits: Vec<RawTokenHit>,
    source: &str,
    lang: &str,
    path: &str,
) -> Vec<FilteredToken> {
    let Some(ts_lang) = tree_sitter_language(lang, path) else {
        return raw_hits
            .into_iter()
            .map(|h| FilteredToken {
                line: h.line,
                ident: h.ident,
            })
            .collect();
    };

    let mut parser = Parser::new();
    if parser.set_language(&ts_lang).is_err() {
        return raw_hits
            .into_iter()
            .map(|h| FilteredToken {
                line: h.line,
                ident: h.ident,
            })
            .collect();
    }

    let Ok(tree) = parse_with_timeout(&mut parser, source, lang) else {
        return raw_hits
            .into_iter()
            .map(|h| FilteredToken {
                line: h.line,
                ident: h.ident,
            })
            .collect();
    };

    // Iterative heap-allocated AST traversal (no recursion).
    let mut comment_ranges: Vec<(usize, usize)> = Vec::new();
    let mut stack = vec![tree.root_node()];
    while let Some(node) = stack.pop() {
        if node.kind().contains("comment") {
            comment_ranges.push((node.start_byte(), node.end_byte()));
            continue;
        }
        let mut cursor = node.walk();
        for child in node.children(&mut cursor) {
            stack.push(child);
        }
    }
    comment_ranges.sort_unstable_by_key(|&(s, e)| (s, e));

    raw_hits
        .into_iter()
        .filter(|h| !is_inside_comment(&comment_ranges, h.start_byte, h.end_byte))
        .map(|h| FilteredToken {
            line: h.line,
            ident: h.ident,
        })
        .collect()
}

fn is_inside_comment(ranges: &[(usize, usize)], start: usize, end: usize) -> bool {
    let idx = ranges.partition_point(|&(rs, _)| rs <= start);
    if idx > 0 {
        let (rs, re) = ranges[idx - 1];
        if start >= rs && end <= re {
            return true;
        }
    }
    false
}

fn get_line<'a>(content: &'a str, starts: &[usize], zero_based_line: usize) -> &'a str {
    let a = starts.get(zero_based_line).copied().unwrap_or(content.len());
    let b = starts
        .get(zero_based_line + 1)
        .copied()
        .unwrap_or(content.len());
    content[a..b].trim()
}

/// O(1)-indexed lookback over Rust attributes/comments above `start_line`.
/// Returns `(is_exempt, is_test_attr)`. Any attribute NOT in `inert_rust_attr` exempts the item.
fn rust_attr_status(content: &str, starts: &[usize], start_line: u32) -> (bool, bool) {
    let mut exempt = false;
    let mut is_test = false;

    let mut check_attr = |text: &str| {
        let mut rest = text.trim_start();
        while let Some(after) = rest.strip_prefix("#[") {
            let end = attr_end(after);
            let (active, test) = attr_is_active(&after[..end]);
            exempt |= active;
            is_test |= test;
            rest = after.get(end + 1..).unwrap_or("").trim_start();
        }
    };

    let mut n = (start_line as usize).saturating_sub(1);
    let own = get_line(content, starts, n);
    if own.starts_with("#[") {
        check_attr(own);
    }

    let mut in_block_comment = false;
    let mut in_multiline_attr = false;
    let mut attr_last = 0usize;
    for _ in 0..MAX_ATTR_LOOKBACK_LINES {
        if n == 0 {
            break;
        }
        n -= 1;
        let mut l = get_line(content, starts, n);
        if let Some(i) = l.rfind("//")
            && l[..i].trim_end().ends_with(']')
        {
            l = l[..i].trim_end();
        }
        if in_block_comment {
            if l.contains("/*") {
                in_block_comment = false;
            }
            continue;
        }
        if in_multiline_attr {
            if l.starts_with("#[") {
                let a = starts.get(n).copied().unwrap_or(content.len());
                let b = starts.get(attr_last + 1).copied().unwrap_or(content.len());
                check_attr(&content[a..b]);
                in_multiline_attr = false;
            }
            continue;
        }
        if l.is_empty() || l.starts_with("//") {
            continue;
        }
        if l.ends_with("*/") {
            if !l.contains("/*") {
                in_block_comment = true;
            }
            continue;
        }
        if l.starts_with("#[") {
            check_attr(l);
            continue;
        }
        if l.ends_with(']') && !l.starts_with("let ") && !l.contains(';') {
            in_multiline_attr = true;
            attr_last = n;
            continue;
        }
        break;
    }

    (exempt, is_test)
}

/// Byte offset of the `]` closing an attribute whose text starts right after `#[`.
fn attr_end(text: &str) -> usize {
    let (mut depth, mut in_str, mut esc) = (0i32, false, false);
    for (i, b) in text.bytes().enumerate() {
        match b {
            _ if esc => esc = false,
            b'\\' if in_str => esc = true,
            b'"' => in_str = !in_str,
            _ if in_str => {}
            b'[' | b'(' | b'{' => depth += 1,
            b']' if depth == 0 => return i,
            b']' | b')' | b'}' => depth -= 1,
            _ => {}
        }
    }
    text.len()
}

/// `(active, is_test)`; looks inside `cfg_attr(predicate, attr, ...)`.
fn attr_is_active(text: &str) -> (bool, bool) {
    let name_of = |t: &str| -> String {
        t.trim_start()
            .chars()
            .take_while(|c| c.is_alphanumeric() || *c == '_' || *c == ':')
            .collect()
    };
    let name = name_of(text);
    if name != "cfg_attr" {
        return (!inert_rust_attr(&name), is_rust_test_attr_name(&name));
    }
    let Some(open) = text.find('(') else {
        return (false, false);
    };
    let (mut depth, mut in_str, mut esc, mut from) = (0i32, false, false, None);
    let (mut active, mut test) = (false, false);
    let body = &text[open + 1..];
    let mut check = |part: &str| {
        let n = name_of(part);
        if !n.is_empty() && n != "cfg_attr" && !inert_rust_attr(&n) {
            active = true;
            test |= is_rust_test_attr_name(&n);
        }
    };
    for (i, b) in body.bytes().enumerate() {
        match b {
            _ if esc => esc = false,
            b'\\' if in_str => esc = true,
            b'"' => in_str = !in_str,
            _ if in_str => {}
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => {
                depth -= 1;
                if depth < 0 {
                    if let Some(f) = from {
                        check(&body[f..i]);
                    }
                    break;
                }
            }
            b',' if depth == 0 => {
                if let Some(f) = from {
                    check(&body[f..i]);
                }
                from = Some(i + 1);
            }
            _ => {}
        }
    }
    (active, test)
}

fn inert_rust_attr(name: &str) -> bool {
    name.starts_with("clippy::")
        || matches!(
            name,
            "inline"
                | "allow"
                | "expect"
                | "warn"
                | "deny"
                | "forbid"
                | "cfg"
                | "cfg_attr"
                | "doc"
                | "must_use"
                | "cold"
                | "track_caller"
                | "target_feature"
                | "deprecated"
                | "rustfmt::skip"
                | "derive"
                | "repr"
                | "non_exhaustive"
        )
}

fn is_rust_test_attr_name(name: &str) -> bool {
    matches!(
        name,
        "test" | "bench" | "rstest" | "proptest" | "quickcheck"
    ) || name.ends_with("::test")
        || name.ends_with("::bench")
        || name.ends_with("::rstest")
}

/// Outermost `extern "C" { ... }` line ranges (strings and comments skipped).
fn extern_c_ranges(src: &str) -> Vec<(u32, u32)> {
    let b = src.as_bytes();
    let (mut out, mut stack, mut line, mut i) = (Vec::new(), Vec::new(), 1u32, 0usize);
    let mut open: Option<(usize, u32)> = None;
    let mut after_extern_c = false;
    while i < b.len() {
        match b[i] {
            b'\n' => line += 1,
            b'/' if b.get(i + 1) == Some(&b'/') => {
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
                continue;
            }
            b'/' if b.get(i + 1) == Some(&b'*') => {
                i += 2;
                while i < b.len() && !(b[i] == b'*' && b.get(i + 1) == Some(&b'/')) {
                    if b[i] == b'\n' {
                        line += 1;
                    }
                    i += 1;
                }
                i += 1;
            }
            b'e' if src[i..].starts_with("extern \"C\"") => {
                after_extern_c = true;
                i += 10;
                continue;
            }
            b'"' | b'\'' => {
                let q = b[i];
                i += 1;
                while i < b.len() && b[i] != q && b[i] != b'\n' {
                    if b[i] == b'\\' {
                        if b.get(i + 1) == Some(&b'\n') {
                            line += 1;
                        }
                        i += 2;
                    } else {
                        i += 1;
                    }
                }
                if i < b.len() && b[i] == b'\n' {
                    continue;
                }
            }
            b'{' => {
                if after_extern_c && open.is_none() {
                    open = Some((stack.len(), line));
                }
                stack.push(());
                after_extern_c = false;
            }
            b'}' => {
                stack.pop();
                if let Some((d, l)) = open
                    && stack.len() == d
                {
                    out.push((l, line));
                    open = None;
                }
                after_extern_c = false;
            }
            c if !c.is_ascii_whitespace() => after_extern_c = false,
            _ => {}
        }
        i += 1;
    }
    if let Some((_, l)) = open {
        out.push((l, line));
    }
    out
}

fn has_word(haystack: &str, word: &str) -> bool {
    let mut start = 0usize;
    while let Some(rel) = haystack[start..].find(word) {
        let idx = start + rel;
        let end = idx + word.len();
        let left_ok = haystack[..idx]
            .chars()
            .next_back()
            .is_none_or(|c| !c.is_alphanumeric() && c != '_');
        let right_ok = haystack[end..]
            .chars()
            .next()
            .is_none_or(|c| !c.is_alphanumeric() && c != '_');
        if left_ok && right_ok {
            return true;
        }
        start = idx + 1;
    }
    false
}

fn has_non_trivial_python_decorator(signature: &str) -> bool {
    if !signature.starts_with('@') {
        return false;
    }
    let header = signature
        .split_once(" async def ")
        .or_else(|| signature.split_once(" def "))
        .map(|(prefix, _)| prefix)
        .unwrap_or(signature);
    for token in header.split_whitespace() {
        if token.starts_with('@') && !matches!(token, "@staticmethod" | "@classmethod") {
            return true;
        }
    }
    false
}

fn is_js_ts_exported_sig(sig: &str) -> bool {
    sig.starts_with("export ")
        || sig.starts_with("exports.")
        || sig.starts_with("module.exports")
}

fn is_js_ts_route_file(path: &str) -> bool {
    if has_dir_segment(path, "pages") || has_dir_segment(path, "routes") {
        return true;
    }
    let fname = path.rsplit('/').next().unwrap_or(path);
    let lower = fname.to_ascii_lowercase();
    if lower.starts_with('+') {
        return true;
    }
    let stem = lower.split('.').next().unwrap_or(&lower);
    if has_dir_segment(path, "app")
        && matches!(
            stem,
            "page"
                | "layout"
                | "route"
                | "loading"
                | "error"
                | "not-found"
                | "template"
                | "default"
                | "middleware"
                | "instrumentation"
                | "opengraph-image"
                | "icon"
                | "apple-icon"
                | "sitemap"
                | "robots"
        )
    {
        return true;
    }
    matches!(
        lower.as_str(),
        "middleware.js"
            | "middleware.ts"
            | "middleware.mjs"
            | "middleware.mts"
            | "instrumentation.js"
            | "instrumentation.ts"
            | "instrumentation.mjs"
            | "instrumentation.mts"
    ) && (path == fname || path.starts_with("src/"))
}

fn is_cpp_operator_overload(name: &str) -> bool {
    name.strip_prefix("operator")
        .is_some_and(|rest| rest.chars().next().is_none_or(|c| !c.is_alphanumeric() && c != '_'))
}

fn has_dir_segment(path: &str, dir: &str) -> bool {
    path.starts_with(&format!("{dir}/")) || path.contains(&format!("/{dir}/"))
}

fn is_test_file(path: &str) -> bool {
    for seg in path.split('/') {
        let lower = seg.to_ascii_lowercase();
        if matches!(
            lower.as_str(),
            "tests" | "test" | "__tests__" | "benches" | "examples" | "fixtures" | "testdata"
        ) {
            return true;
        }
    }
    let fname = path.rsplit('/').next().unwrap_or(path).to_ascii_lowercase();
    if fname == "conftest.py" || fname.starts_with("test_") {
        return true;
    }
    [
        "_test.rs",
        "_test.py",
        "_test.cpp",
        "_test.cc",
        "_test.cxx",
        "_test.js",
        "_test.ts",
        "_test.zig",
        ".test.js",
        ".test.jsx",
        ".test.mjs",
        ".test.cjs",
        ".test.ts",
        ".test.tsx",
        ".spec.js",
        ".spec.jsx",
        ".spec.mjs",
        ".spec.cjs",
        ".spec.ts",
        ".spec.tsx",
    ]
    .iter()
    .any(|suffix| fname.ends_with(suffix))
}

fn is_rust_binary_file(path: &str) -> bool {
    path == "main.rs"
        || path.ends_with("/main.rs")
        || path == "build.rs"
        || path.ends_with("/build.rs")
        || has_dir_segment(path, "bin")
}

fn is_zig_binary_file(path: &str) -> bool {
    path == "main.zig"
        || path.ends_with("/main.zig")
        || path == "build.zig"
        || path.ends_with("/build.zig")
}

fn is_cpp_header(path: &str) -> bool {
    let lower = path.to_ascii_lowercase();
    [".h", ".hpp", ".hh", ".hxx", ".h++", ".ipp", ".tpp", ".inl"]
        .iter()
        .any(|ext| lower.ends_with(ext))
}

fn is_special_or_entry_file(path: &str) -> bool {
    if is_test_file(path) || is_cpp_header(path) || is_js_ts_route_file(path) {
        return true;
    }
    if has_dir_segment(path, "bin") {
        return true;
    }
    let fname = path.rsplit('/').next().unwrap_or(path).to_ascii_lowercase();
    matches!(
        fname.as_str(),
        "lib.rs"
            | "mod.rs"
            | "build.rs"
            | "__init__.py"
            | "__main__.py"
            | "setup.py"
            | "build.zig"
            | "root.zig"
    ) || fname.starts_with("main.")
        || fname.starts_with("index.")
        || fname.contains(".config.")
        || fname.ends_with(".d.ts")
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};

    struct TempRepo {
        root: PathBuf,
    }

    impl TempRepo {
        fn new(label: &str) -> Self {
            static COUNTER: AtomicU64 = AtomicU64::new(0);
            let id = COUNTER.fetch_add(1, Ordering::Relaxed);
            let root = std::env::temp_dir().join(format!(
                "cairn_dead_test_{}_{}_{}",
                label,
                std::process::id(),
                id
            ));
            let _ = std::fs::remove_dir_all(&root);
            std::fs::create_dir_all(&root).unwrap();
            Self { root }
        }

        fn write(&self, rel: &str, content: &str) {
            let full = self.root.join(rel);
            if let Some(parent) = full.parent() {
                std::fs::create_dir_all(parent).unwrap();
            }
            std::fs::write(full, content).unwrap();
        }

        fn index(&self) -> Database {
            let mut db = Database::open_in_memory().unwrap();
            crate::scanner::scan_repo(&self.root, &mut db, true).unwrap();
            db
        }
    }

    impl Drop for TempRepo {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.root);
        }
    }

    #[test]
    fn orphan_mode_finds_dead_private_fn_and_dead_island_while_rescuing_callbacks() {
        let repo = TempRepo::new("orphan");
        repo.write(
            "src/main.rs",
            r#"
trait Worker {
    fn work(&self);
}

struct Impl;

impl Worker for Impl {
    fn work(&self) {}
}

fn dead_solo() -> i32 {
    1
}

fn dead_a() -> i32 {
    dead_b()
}

fn dead_b() -> i32 {
    2
}

fn dead_recurse(n: i32) -> i32 {
    if n <= 0 { 0 } else { dead_recurse(n - 1) }
}

fn used_callback(x: i32) -> i32 {
    x + 1
}

#[test]
fn unit_test_fn() {
    let _ = 1;
}

fn main() {
    // dead_solo is only mentioned in a comment and must remain dead
    let items = [1, 2, 3];
    let _: Vec<i32> = items.into_iter().map(used_callback).collect();
    let w = Impl;
    w.work();
}
"#,
        );
        repo.write(
            "src/ui.js",
            r#"
function js_callback(v) {
    return v * 2;
}

function dead_js() {
    return 99;
}

export function run(list) {
    const clean = "x".replace(/["']/g, "");
    void clean;
    return list.map(js_callback);
}
"#,
        );

        let db = repo.index();
        let out = cmd_dead(&db, &repo.root, &[], None, false, 50).unwrap();

        assert!(out.contains("dead_solo"), "expected dead_solo:\n{out}");
        assert!(out.contains("dead_a"), "expected dead_a:\n{out}");
        assert!(out.contains("dead_b"), "expected dead_b:\n{out}");
        assert!(out.contains("dead_recurse"), "expected dead_recurse:\n{out}");
        assert!(out.contains("dead_js"), "expected dead_js:\n{out}");

        assert!(!out.contains("used_callback"), "used_callback rescued:\n{out}");
        assert!(!out.contains("js_callback"), "js_callback rescued past regex:\n{out}");
        assert!(!out.contains("unit_test_fn"), "#[test] exempt:\n{out}");
        assert!(!out.contains("Impl::work"), "trait impl exempt:\n{out}");
        assert!(!out.contains("work ("), "trait impl exempt:\n{out}");
    }

    #[test]
    fn orphan_mode_hides_exported_by_default_and_keeps_exported_callees_alive() {
        let repo = TempRepo::new("exported");
        repo.write(
            "src/lib.rs",
            r#"
fn private_helper() -> i32 {
    42
}

pub fn public_api() -> i32 {
    private_helper()
}
"#,
        );

        let db = repo.index();
        let hidden = cmd_dead(&db, &repo.root, &[], None, false, 50).unwrap();
        assert!(hidden.contains("(none)"), "expected none:\n{hidden}");
        assert!(
            hidden.contains("1 exported symbol(s) hidden"),
            "expected hidden count:\n{hidden}"
        );
        assert!(
            !hidden.contains("private_helper"),
            "private_helper must stay alive:\n{hidden}"
        );

        let shown = cmd_dead(&db, &repo.root, &[], None, true, 50).unwrap();
        assert!(
            shown.contains("public_api [exported]"),
            "expected exported marker:\n{shown}"
        );
        assert!(shown.contains("medium"), "expected medium severity:\n{shown}");
        assert!(
            !shown.contains("private_helper"),
            "private_helper must stay alive:\n{shown}"
        );
    }

    #[test]
    fn reachability_from_entry_shakes_unreachable_islands_and_files() {
        let repo = TempRepo::new("reach");
        repo.write(
            "src/main.rs",
            r#"
fn used_cb(x: i32) -> i32 {
    x * 2
}

fn main() {
    let vals = [1, 2];
    let _: Vec<i32> = vals.into_iter().map(used_cb).collect();
}
"#,
        );
        repo.write(
            "src/island.rs",
            r#"
fn island_worker() -> i32 {
    7
}

pub fn island_entry() -> i32 {
    island_worker()
}
"#,
        );

        let db = repo.index();
        let out = cmd_dead(&db, &repo.root, &["main".to_string()], None, false, 50).unwrap();

        assert!(out.contains("island_entry"), "expected island_entry:\n{out}");
        assert!(out.contains("island_worker"), "expected island_worker:\n{out}");
        assert!(out.contains("src/island.rs"), "expected unreachable file:\n{out}");
        assert!(!out.contains("used_cb"), "used_cb should be reachable:\n{out}");
        assert!(out.contains("Unreachable files:"), "expected heading:\n{out}");
    }

    #[test]
    fn static_const_macro_and_serde_attr_rescue_targets() {
        let repo = TempRepo::new("non_callable_refs");
        repo.write(
            "src/lib.rs",
            r#"
fn handle_a() {}
fn default_port() -> u16 { 8080 }
fn truly_dead() {}

pub static HANDLERS: &[fn()] = &[handle_a];

#[derive(Deserialize)]
pub struct Config {
    #[serde(default = "default_port")]
    pub port: u16,
}
"#,
        );
        repo.write(
            "src/dispatch.py",
            r#"
def _py_handler():
    return 1

def _py_dead():
    return 2

HANDLERS = {"a": _py_handler}
"#,
        );
        repo.write(
            "src/dispatch.js",
            r#"
function jsHandler() { return 1; }
function jsDead() { return 2; }
export const TABLE = { a: jsHandler };
"#,
        );

        let db = repo.index();
        let out = cmd_dead(&db, &repo.root, &[], None, false, 50).unwrap();

        assert!(!out.contains("handle_a"), "static ref must keep handle_a alive:\n{out}");
        assert!(!out.contains("default_port"), "serde attr must keep default_port alive:\n{out}");
        assert!(!out.contains("_py_handler"), "Python dict must keep _py_handler alive:\n{out}");
        assert!(!out.contains("jsHandler"), "JS object must keep jsHandler alive:\n{out}");

        assert!(out.contains("truly_dead"), "expected truly_dead:\n{out}");
        assert!(out.contains("_py_dead"), "expected _py_dead:\n{out}");
        assert!(out.contains("jsDead"), "expected jsDead:\n{out}");
    }

    #[test]
    fn reachability_from_executes_file_top_drop_dunders_and_cpp_ctors_but_not_tests() {
        let repo = TempRepo::new("implicit_reach");
        repo.write(
            "src/main.rs",
            r#"
mod worker;
fn main() {
    worker::run();
}
"#,
        );
        repo.write(
            "src/worker.rs",
            r#"
fn init_helper() {}
fn drop_helper() {}
fn dead_helper() {}
fn test_helper() {}

static INIT: fn() = init_helper;

struct Guard;
impl Drop for Guard {
    fn drop(&mut self) {
        drop_helper();
    }
}

pub fn run() {
    let _g = Guard;
}

#[test]
fn some_test() {
    test_helper();
}
"#,
        );

        let db = repo.index();
        let out = cmd_dead(&db, &repo.root, &["main".to_string()], None, false, 50).unwrap();

        assert!(!out.contains("init_helper"), "top-level static must be live:\n{out}");
        assert!(!out.contains("drop_helper"), "Drop impl must be live:\n{out}");
        assert!(out.contains("dead_helper"), "expected dead_helper:\n{out}");
        assert!(out.contains("test_helper"), "test_helper must not be live via --from main:\n{out}");
    }

    #[test]
    fn homonym_storm_5000_functions_runs_in_linear_time_and_memory() {
        let repo = TempRepo::new("homonym_storm");
        let mut src = String::new();
        for _ in 0..5_000 {
            src.push_str("fn a(){a()}\n");
        }
        repo.write("src/storm.rs", &src);

        let db = repo.index();
        let start = std::time::Instant::now();
        let out = cmd_dead(&db, &repo.root, &[], None, false, 5).unwrap();
        let elapsed = start.elapsed();

        assert!(elapsed.as_secs() < 5, "homonym storm too slow: {elapsed:?}");
        assert!(
            out.contains("Summary: 5000 unused symbol(s) (5000 high, 0 medium)"),
            "expected all 5000 homonyms dead:\n{out}"
        );
    }

    #[test]
    fn exempts_rust_unknown_attrs_pymethods_pub_trait_defaults_cpp_override_and_js_private_refs() {
        let repo = TempRepo::new("exemptions");
        repo.write(
            "src/lib.rs",
            r#"
#[panic_handler]
fn my_panic(_: &()) -> ! {
    loop {}
}

#[no_mangle]
/// doc line 1
/// doc line 2
/// doc line 3
/// doc line 4
/// doc line 5
/// doc line 6
/// doc line 7
/// doc line 8
/// doc line 9
/// doc line 10
fn exported_c_sym() {}

pub trait Plugin {
    fn default_hook(&self) {}
}

struct PyObj;

#[pymethods]
impl PyObj {
    fn py_exposed(&self) {}
}

fn still_dead() {}
"#,
        );
        repo.write(
            "src/native.cpp",
            r#"
extern "C" void c_entry() {}
struct Child : Base {
    void update() override {}
};
static void cpp_dead() {}
"#,
        );
        repo.write(
            "src/priv.js",
            r#"
export class Box {
    #secret() { return 42; }
    #deadSecret() { return 0; }
    run(list) {
        return list.map(this.#secret);
    }
}
"#,
        );

        let db = repo.index();
        let out = cmd_dead(&db, &repo.root, &[], None, false, 50).unwrap();

        assert!(!out.contains("my_panic"), "#[panic_handler] exempt:\n{out}");
        assert!(!out.contains("exported_c_sym"), "#[no_mangle] past 10 doc lines exempt:\n{out}");
        assert!(!out.contains("default_hook"), "pub trait default method is exported:\n{out}");
        assert!(!out.contains("py_exposed"), "#[pymethods] impl exempt:\n{out}");
        assert!(!out.contains("c_entry"), "C++ extern \"C\" exempt:\n{out}");
        assert!(!out.contains("Child::update"), "C++ override exempt:\n{out}");
        assert!(!out.contains("#secret"), "JS #private ref rescued:\n{out}");

        assert!(out.contains("still_dead"), "expected still_dead:\n{out}");
        assert!(out.contains("cpp_dead"), "expected cpp_dead:\n{out}");
        assert!(out.contains("#deadSecret"), "expected #deadSecret:\n{out}");
    }

    #[test]
    fn deterministic_comment_stripping_across_more_than_32_files() {
        let repo = TempRepo::new("det_comments");
        repo.write("src/lib.rs", "fn dead_target() {}\n");
        for i in 0..40 {
            repo.write(
                &format!("src/f{i:02}.rs"),
                "// dead_target mentioned only in a comment\npub fn keep() {}\n",
            );
        }

        let db = repo.index();
        let out = cmd_dead(&db, &repo.root, &[], None, false, 50).unwrap();
        assert!(
            out.contains("dead_target"),
            "comment stripping must remain deterministic past 32 files:\n{out}"
        );
    }

    #[test]
    fn angular_src_app_detects_dead_code_while_nextjs_app_page_exports_stay_exempt() {
        let repo = TempRepo::new("app_dir");
        repo.write(
            "src/app/user.service.ts",
            r#"
function deadAngularHelper() {
    return 1;
}
export class UserService {
    #deadPrivate() { return 2; }
}
"#,
        );
        repo.write(
            "src/app/dashboard/page.tsx",
            r#"
function deadPageHelper() {
    return 3;
}
function livePageHelper() {
    return 4;
}
export default function Page() {
    return livePageHelper();
}
"#,
        );

        let db = repo.index();
        let out = cmd_dead(&db, &repo.root, &[], None, false, 50).unwrap();

        assert!(out.contains("deadAngularHelper"), "Angular src/app/ dead fn must be flagged:\n{out}");
        assert!(out.contains("#deadPrivate"), "Angular src/app/ dead private method must be flagged:\n{out}");
        assert!(out.contains("deadPageHelper"), "Dead helper inside Next.js page.tsx must be flagged:\n{out}");
        assert!(!out.contains("Page ("), "Next.js page export must stay exempt:\n{out}");
        assert!(!out.contains("livePageHelper"), "Helper called by page export must stay alive:\n{out}");
    }

    #[test]
    fn homonym_delegation_and_turbofish_rescue_target() {
        let repo = TempRepo::new("homonym_deleg");
        repo.write(
            "src/lib.rs",
            r#"
struct Inner;
impl Inner {
    fn len(&self) -> usize { 1 }
}

pub struct Outer {
    inner: Inner,
}
impl Outer {
    pub fn len(&self) -> usize {
        self.inner.len()
    }
}

mod imp {
    pub(super) fn open<T>() {}
}
pub fn open() {
    imp::open::<u32>();
}

fn truly_dead() {}
"#,
        );

        let db = repo.index();
        let out = cmd_dead(&db, &repo.root, &[], None, false, 50).unwrap();
        assert!(!out.contains("Inner::len"), "Outer::len delegates to Inner::len:\n{out}");
        assert!(!out.contains("open ("), "open delegates to imp::open::<u32>():\n{out}");
        assert!(!out.contains("imp::open"), "open delegates to imp::open::<u32>():\n{out}");
        assert!(out.contains("truly_dead"), "expected truly_dead:\n{out}");
    }

    #[test]
    fn sibling_nested_function_passed_as_callback_is_rescued() {
        let repo = TempRepo::new("nested_sibling");
        repo.write(
            "src/app.js",
            r#"
export function App() {
    function helper(x) { return x + 1; }
    function user(l) { return l.map(helper); }
    function unusedNestedJs() { return 0; }
    return user([1, 2]);
}
"#,
        );
        repo.write(
            "src/app.py",
            r#"
def app():
    def py_helper(x):
        return x + 1
    def py_user(items):
        return list(map(py_helper, items))
    def unused_nested_py():
        return 0
    return py_user([1, 2])
"#,
        );
        repo.write(
            "src/lib.rs",
            r#"
pub fn rs_app() -> Vec<i32> {
    fn rs_helper(x: i32) -> i32 { x + 1 }
    fn rs_user(items: &[i32]) -> Vec<i32> { items.iter().copied().map(rs_helper).collect() }
    fn unused_nested_rs() -> i32 { 0 }
    rs_user(&[1, 2])
}
"#,
        );

        let db = repo.index();
        let out = cmd_dead(&db, &repo.root, &[], None, false, 50).unwrap();
        assert!(!out.contains("helper"), "sibling JS/Py/Rs helper must be rescued:\n{out}");
        assert!(!out.contains("py_helper"), "sibling Python helper must be rescued:\n{out}");
        assert!(!out.contains("rs_helper"), "sibling Rust helper must be rescued:\n{out}");
        assert!(out.contains("unusedNestedJs"), "expected unusedNestedJs:\n{out}");
        assert!(out.contains("unused_nested_py"), "expected unused_nested_py:\n{out}");
        assert!(out.contains("unused_nested_rs"), "expected unused_nested_rs:\n{out}");
    }

    #[test]
    fn homonym_classes_with_ctors_and_nested_homonyms_scale_linearly() {
        let repo = TempRepo::new("homonym_ctors_nested");
        let mut js = String::new();
        for i in 0..1500 {
            js.push_str(&format!(
                "class Dup {{ constructor() {{}} }}\nfunction wrap_{i}() {{ function h() {{ h(); }} }}\n"
            ));
        }
        repo.write("src/bulk.js", &js);

        let db = repo.index();
        let t0 = std::time::Instant::now();
        let _out = cmd_dead(&db, &repo.root, &[], None, false, 20).unwrap();
        let elapsed = t0.elapsed();
        assert!(
            elapsed.as_secs_f64() < 2.0,
            "homonym classes & nested functions took too long: {elapsed:?}"
        );
    }

    #[test]
    fn round2_exemptions_cpp_extern_c_block_rust_cfg_attr_and_js_default_export() {
        let repo = TempRepo::new("round2_exempt");
        repo.write(
            "src/ffi.cpp",
            r#"
extern "C" {
    void f1() {}
    void f2() {}
}
extern "C"{
    void f3() {}
}
extern "C"
{
    void f4() {}
}
struct Base {
    virtual void vhook() {}
    void fhook() final {}
};
JNIEXPORT void jni_fn() {}
__declspec(dllexport) void dll_fn() {}
static void really_dead_cpp() {}
"#,
        );
        repo.write(
            "src/lib.rs",
            r#"
#[cfg_attr(unix, no_mangle)]
fn cfg_exported() {}

#[inline] #[no_mangle]
fn multi_attr_exported() {}

#[cfg_attr(
    all(unix, not(target_os = "macos")),
    no_mangle
)] // trailing comment after attr
fn multiline_cfg_exported() {}

fn really_dead_rs() {}
"#,
        );
        repo.write(
            "src/mod.js",
            r#"
export default function realHandler() { return 1; }
function unusedInMod() { return 2; }
"#,
        );
        repo.write(
            "src/index.js",
            r#"
import customAlias from './mod.js';
export function boot() { return customAlias(); }
"#,
        );

        let db = repo.index();
        let out_orphan = cmd_dead(&db, &repo.root, &[], None, false, 50).unwrap();
        for exempt in [
            "f1",
            "f2",
            "f3",
            "f4",
            "vhook",
            "fhook",
            "jni_fn",
            "dll_fn",
            "cfg_exported",
            "multi_attr_exported",
            "multiline_cfg_exported",
        ] {
            assert!(!out_orphan.contains(exempt), "{exempt} should be exempt:\n{out_orphan}");
        }
        assert!(out_orphan.contains("really_dead_cpp"), "expected really_dead_cpp:\n{out_orphan}");
        assert!(out_orphan.contains("really_dead_rs"), "expected really_dead_rs:\n{out_orphan}");

        let out_from = cmd_dead(
            &db,
            &repo.root,
            &["src/index.js".to_string()],
            None,
            false,
            50,
        )
        .unwrap();
        assert!(
            !out_from.contains("realHandler"),
            "export default in reached file must stay alive under --from:\n{out_from}"
        );
        assert!(
            out_from.contains("unusedInMod"),
            "expected unusedInMod unreachable under --from:\n{out_from}"
        );
    }

    #[test]
    fn single_line_many_rust_functions_stays_fast() {
        let repo = TempRepo::new("single_line_rs");
        let mut rs = "#[inline] ".repeat(5_000);
        for i in 0..5_000 {
            rs.push_str(&format!("fn f_{i}() {{}} "));
        }
        repo.write("src/one_line.rs", &rs);

        let db = repo.index();
        let t0 = std::time::Instant::now();
        let _out = cmd_dead(&db, &repo.root, &[], None, false, 20).unwrap();
        let elapsed = t0.elapsed();
        assert!(
            elapsed.as_secs_f64() < 1.5,
            "single-line rust file took too long: {elapsed:?}"
        );
    }

    #[test]
    fn zig_and_glsl_voxel_orphan_and_reachability() {
        let repo = TempRepo::new("zig_glsl_voxel");
        repo.write(
            "build.zig",
            "pub fn build(b: *std.Build) void {\n    _ = b;\n}\n",
        );
        repo.write(
            "src/chunk.zig",
            "pub fn mesh_chunk() void {}\n\
             fn dead_chunk_helper() void {}\n\
             fn only_tested() void {}\n\
             pub const Voxel = struct {\n\
                 pub fn format(self: Voxel) void { _ = self; }\n\
             };\n\
             test \"only tested\" {\n\
                 only_tested();\n\
             }\n",
        );
        repo.write(
            "src/main.zig",
            "const chunk = @import(\"chunk.zig\");\n\
             const voxel_frag = @embedFile(\"../shaders/voxel.frag\");\n\
             pub export fn plugin_entry() void {}\n\
             fn dead_main_helper() void {}\n\
             pub fn main() void {\n\
                 _ = voxel_frag;\n\
                 chunk.mesh_chunk();\n\
             }\n",
        );
        repo.write(
            "shaders/noise.glsl",
            "#version 450\n\
             float fbm3d(vec3 p) { return p.x; }\n\
             float unused_noise(vec3 p) { return p.y; }\n",
        );
        repo.write(
            "shaders/voxel.frag",
            "#version 450\n\
             #include \"noise.glsl\"\n\
             void main() {\n\
                 float v = fbm3d(vec3(1.0));\n\
                 gl_FragColor = vec4(v);\n\
             }\n",
        );

        let db = repo.index();

        let out_orphan = cmd_dead(&db, &repo.root, &[], None, false, 50).unwrap();
        for exempt in ["build", "plugin_entry", "format", "only_tested"] {
            assert!(
                !out_orphan.contains(exempt),
                "{exempt} should not be flagged in orphan mode:\n{out_orphan}"
            );
        }
        assert!(
            out_orphan.contains("dead_chunk_helper"),
            "expected dead_chunk_helper:\n{out_orphan}"
        );
        assert!(
            out_orphan.contains("dead_main_helper"),
            "expected dead_main_helper:\n{out_orphan}"
        );
        assert!(
            out_orphan.contains("unused_noise"),
            "expected unused_noise:\n{out_orphan}"
        );
        assert!(
            !out_orphan.contains("fbm3d"),
            "fbm3d called by voxel.frag main() must stay alive:\n{out_orphan}"
        );

        let out_from = cmd_dead(
            &db,
            &repo.root,
            &["src/main.zig".to_string()],
            None,
            false,
            50,
        )
        .unwrap();
        assert!(
            !out_from.contains("fbm3d"),
            "GLSL main() reached via @embedFile must keep fbm3d alive:\n{out_from}"
        );
        assert!(
            out_from.contains("unused_noise"),
            "expected unused_noise unreachable under --from:\n{out_from}"
        );
        assert!(
            out_from.contains("only_tested"),
            "test-only helper should be unreachable under --from:\n{out_from}"
        );
        assert!(
            out_from.contains("dead_chunk_helper"),
            "expected dead_chunk_helper unreachable under --from:\n{out_from}"
        );
    }

    #[test]
    fn zig_generic_methods_hashmap_context_and_panic_override() {
        let repo = TempRepo::new("zig_generic_exempts");
        repo.write(
            "src/list.zig",
            "pub fn List(comptime T: type) type {\n\
                 return struct {\n\
                     item: T,\n\
                     pub fn append(self: *@This()) void {\n\
                         self.internal_used();\n\
                     }\n\
                     fn internal_used(self: *@This()) void { _ = self; }\n\
                     fn internal_unused(self: *@This()) void { _ = self; }\n\
                 };\n\
             }\n\
             pub const Ctx = struct {\n\
                 pub fn hash(self: Ctx, k: u64) u64 { _ = self; return k; }\n\
                 pub fn eql(self: Ctx, a: u64, b: u64) bool { _ = self; return a == b; }\n\
             };\n\
             pub fn panic(msg: []const u8) noreturn {\n\
                 _ = msg;\n\
                 while (true) {}\n\
             }\n",
        );
        repo.write(
            "src/use_list.zig",
            "pub fn trigger(p: anytype) void {\n\
                 p.internal_used();\n\
             }\n",
        );

        let db = repo.index();
        let out_orphan = cmd_dead(&db, &repo.root, &[], None, false, 50).unwrap();
        for alive_or_exempt in ["append", "internal_used", "hash", "eql", "panic"] {
            assert!(
                !out_orphan.contains(alive_or_exempt),
                "{alive_or_exempt} should not be flagged in orphan mode:\n{out_orphan}"
            );
        }
        assert!(
            out_orphan.contains("internal_unused"),
            "unused method inside generic struct should still be flagged:\n{out_orphan}"
        );

        let out_with_exp = cmd_dead(&db, &repo.root, &[], None, true, 50).unwrap();
        assert!(
            out_with_exp.contains("append"),
            "pub method on pub generic type should be reported as [exported] with --include-exported:\n{out_with_exp}"
        );
    }
}
