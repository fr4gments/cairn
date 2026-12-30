use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap, HashSet, VecDeque};
use std::fmt::Write as _;
use std::path::Path;

use anyhow::{Context, Result, bail};

use crate::db::{CompactEdge, Database, languages_compatible};
use crate::model::{Confidence, EdgeKind, FileMeta, SymbolKind, SymbolRecord};
use crate::query::{
    ConfinedRead, read_confined_file, sanitize_code_line, sanitize_explore_label, sanitize_inline,
    truncate_chars,
};

const TRACE_MAX_SNIPPET_CHARS: usize = 240;
const TRACE_MAX_SNIPPET_CACHE_BYTES: usize = 32 * 1024 * 1024;
const TRACE_MAX_TOTAL_BYTES: usize = 64 * 1024;
const MAX_ENDPOINT_MATCHES: usize = 32;
const MAX_TOTAL_BFS_WORK: usize = 250_000;
const MAX_PARENT_HOPS: usize = 32;
const MAX_SUFFIX_DEPTH: usize = 16;
/// Constructors followed per type; real overload sets are far smaller.
const MAX_CTORS_PER_TYPE: usize = 64;
const TRUNCATION_NOTICE: &str = "\n... (output truncated at 64 KiB)";

#[derive(Debug, Clone, Copy)]
pub struct TraceOptions {
    pub max_depth: usize,
    pub max_paths: usize,
    pub snippets: bool,
    pub exact_only: bool,
}

impl Default for TraceOptions {
    fn default() -> Self {
        Self {
            max_depth: 8,
            max_paths: 3,
            snippets: false,
            exact_only: false,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum RealNode {
    Sym(i64),
    File(i64),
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

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum HopKind {
    Calls,
    ReadsUniform,
    IncludesFile,
    ShaderEntry,
}

impl HopKind {
    fn as_str(self) -> &'static str {
        match self {
            HopKind::Calls => "calls",
            HopKind::ReadsUniform => "reads_uniform",
            HopKind::IncludesFile => "includes_file",
            HopKind::ShaderEntry => "shader_entry",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct EdgeMeta {
    src_file_id: i64,
    line: u32,
    kind: HopKind,
    confidence: Confidence,
}

impl EdgeMeta {
    fn confidence_rank(self) -> u8 {
        confidence_rank(self.confidence)
    }
}

fn confidence_rank(c: Confidence) -> u8 {
    match c {
        Confidence::Exact => 0,
        Confidence::Local => 1,
        Confidence::Ambiguous => 2,
        Confidence::Unresolved | Confidence::External => 3,
    }
}

#[derive(Debug, Clone, Copy)]
struct RealOutEdge {
    dst: u32,
    meta: EdgeMeta,
}

#[derive(Debug, Clone, Copy)]
struct HubOutEdge {
    hub: u32,
    meta: EdgeMeta,
}

#[derive(Debug, Clone, Eq, PartialEq)]
struct TracePath {
    hops_count: u16,
    ambig_hops: u16,
    nodes: Vec<u32>,
    hops: Vec<EdgeMeta>,
}

impl Ord for TracePath {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        (self.hops_count, self.ambig_hops, &self.nodes).cmp(&(
            other.hops_count,
            other.ambig_hops,
            &other.nodes,
        ))
    }
}

impl PartialOrd for TracePath {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Debug, Clone, Copy, Eq, PartialEq)]
struct SearchState {
    hops: u16,
    ambig: u16,
    node: u32,
}

impl Ord for SearchState {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        (self.hops, self.ambig, self.node).cmp(&(other.hops, other.ambig, other.node))
    }
}

impl PartialOrd for SearchState {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

struct EndpointSet {
    nodes: Vec<RealNode>,
    label: String,
}

struct GraphData {
    symbols: Vec<SymbolRecord>,
    sym_by_id: HashMap<i64, usize>,
    files_by_id: HashMap<i64, FileMeta>,
    node_ids: HashMap<RealNode, u32>,
    nodes: Vec<RealNode>,
    out_real: Vec<Vec<RealOutEdge>>,
    out_hub: Vec<Vec<HubOutEdge>>,
    hub_targets: Vec<Vec<u32>>,
    in_real: Vec<Vec<u32>>,
    in_hub: Vec<Vec<u32>>,
    hub_sources: Vec<Vec<u32>>,
    hub_ids: HashMap<(LangGroup, String), u32>,
    callable_by_name: HashMap<(LangGroup, String), Vec<u32>>,
    callable_by_qname: HashMap<(LangGroup, String), Vec<u32>>,
    callable_by_suffix: HashMap<(LangGroup, String), Vec<u32>>,
}

impl GraphData {
    fn new(symbols: Vec<SymbolRecord>, files: HashMap<String, FileMeta>) -> Self {
        let mut sym_by_id = HashMap::with_capacity(symbols.len());
        let mut files_by_id: HashMap<i64, FileMeta> = HashMap::with_capacity(files.len());
        let mut sorted_files: Vec<FileMeta> = files.into_values().collect();
        sorted_files.sort_by(|a, b| a.path.cmp(&b.path).then_with(|| a.id.cmp(&b.id)));

        let total_nodes = symbols.len() + sorted_files.len();
        let mut node_ids = HashMap::with_capacity(total_nodes);
        let mut nodes = Vec::with_capacity(total_nodes);

        let mut callable_by_name: HashMap<(LangGroup, String), Vec<u32>> = HashMap::new();
        let mut callable_by_qname: HashMap<(LangGroup, String), Vec<u32>> = HashMap::new();
        let mut callable_by_suffix: HashMap<(LangGroup, String), Vec<u32>> = HashMap::new();

        for (idx, sym) in symbols.iter().enumerate() {
            sym_by_id.insert(sym.id, idx);
            let nid = nodes.len() as u32;
            let rn = RealNode::Sym(sym.id);
            node_ids.insert(rn, nid);
            nodes.push(rn);

            if is_callable(sym.kind) && !sym.is_declaration {
                let lg = LangGroup::from_lang(&sym.language);
                callable_by_name
                    .entry((lg, sym.name.clone()))
                    .or_default()
                    .push(nid);
                callable_by_qname
                    .entry((lg, sym.qualified_name.clone()))
                    .or_default()
                    .push(nid);
                let mut rest = sym.qualified_name.as_str();
                let mut depth = 0usize;
                while let Some((_, tail)) = rest.split_once("::") {
                    if !tail.contains("::") || depth >= MAX_SUFFIX_DEPTH {
                        break;
                    }
                    depth += 1;
                    callable_by_suffix
                        .entry((lg, tail.to_string()))
                        .or_default()
                        .push(nid);
                    rest = tail;
                }
            }
        }

        for meta in sorted_files {
            let nid = nodes.len() as u32;
            let rn = RealNode::File(meta.id);
            node_ids.insert(rn, nid);
            nodes.push(rn);
            files_by_id.insert(meta.id, meta);
        }

        let n = nodes.len();
        Self {
            symbols,
            sym_by_id,
            files_by_id,
            node_ids,
            nodes,
            out_real: vec![Vec::new(); n],
            out_hub: vec![Vec::new(); n],
            hub_targets: Vec::new(),
            in_real: vec![Vec::new(); n],
            in_hub: vec![Vec::new(); n],
            hub_sources: Vec::new(),
            hub_ids: HashMap::new(),
            callable_by_name,
            callable_by_qname,
            callable_by_suffix,
        }
    }

    fn real_id(&self, rn: RealNode) -> Option<u32> {
        self.node_ids.get(&rn).copied()
    }

    /// Duplicates are merged in `finalize_reverse_and_sort` (sorting beats a linear scan per insert).
    fn add_real_edge(&mut self, src: u32, dst: u32, meta: EdgeMeta) {
        self.out_real[src as usize].push(RealOutEdge { dst, meta });
    }

    fn add_hub_edge(&mut self, src: u32, hub: u32, meta: EdgeMeta) {
        self.out_hub[src as usize].push(HubOutEdge { hub, meta });
    }

    fn get_or_create_hub(&mut self, lg: LangGroup, name: &str, suffix_match: bool) -> u32 {
        let key = (lg, name.to_string());
        if let Some(&hid) = self.hub_ids.get(&key) {
            return hid;
        }

        let mut targets: Vec<u32> = Vec::new();
        if let Some(list) = self.callable_by_qname.get(&key) {
            targets.extend(list.iter().copied());
        }
        if let Some(list) = self.callable_by_name.get(&key) {
            targets.extend(list.iter().copied());
        }
        if suffix_match && let Some(list) = self.callable_by_suffix.get(&key) {
            targets.extend(list.iter().copied());
        }
        targets.sort_unstable();
        targets.dedup();

        let hid = self.hub_targets.len() as u32;
        self.hub_targets.push(targets);
        self.hub_sources.push(Vec::new());
        self.hub_ids.insert(key, hid);
        hid
    }

    fn finalize_reverse_and_sort(&mut self) {
        let n = self.nodes.len();
        self.in_real = vec![Vec::new(); n];
        self.in_hub = vec![Vec::new(); n];
        let h_count = self.hub_targets.len();
        self.hub_sources = vec![Vec::new(); h_count];

        for u in 0..n {
            self.out_real[u].sort_by_key(|e| {
                (e.dst, e.meta.confidence_rank(), e.meta.src_file_id, e.meta.line)
            });
            self.out_real[u].dedup_by_key(|e| e.dst);
            for e in &self.out_real[u] {
                self.in_real[e.dst as usize].push(u as u32);
            }
            self.out_hub[u].sort_by_key(|e| (e.hub, e.meta.src_file_id, e.meta.line));
            self.out_hub[u].dedup_by_key(|e| e.hub);
            for e in &self.out_hub[u] {
                self.hub_sources[e.hub as usize].push(u as u32);
            }
        }

        for h in 0..h_count {
            for &v in &self.hub_targets[h] {
                self.in_hub[v as usize].push(h as u32);
            }
            self.hub_sources[h].sort_unstable();
            self.hub_sources[h].dedup();
        }
    }

    fn sym_by_node(&self, nid: u32) -> Option<&SymbolRecord> {
        match self.nodes[nid as usize] {
            RealNode::Sym(sid) => self.sym_by_id.get(&sid).map(|&idx| &self.symbols[idx]),
            RealNode::File(_) => None,
        }
    }

    fn file_by_node(&self, nid: u32) -> Option<&FileMeta> {
        match self.nodes[nid as usize] {
            RealNode::File(fid) => self.files_by_id.get(&fid),
            RealNode::Sym(_) => None,
        }
    }

    fn compute_sources(&self, e: &CompactEdge) -> Vec<u32> {
        let mut out = Vec::with_capacity(2);
        if let Some(sid) = e.src_symbol_id
            && let Some(&sidx) = self.sym_by_id.get(&sid)
        {
            let sym = &self.symbols[sidx];
            if let Some(src_nid) = self.real_id(RealNode::Sym(sid)) {
                out.push(src_nid);
            }
            if !is_callable(sym.kind) {
                if let Some(enc_sid) = self.enclosing_callable(sid) {
                    if let Some(enc_nid) = self.real_id(RealNode::Sym(enc_sid))
                        && !out.contains(&enc_nid)
                    {
                        out.push(enc_nid);
                    }
                } else if let Some(fid_nid) = self.real_id(RealNode::File(e.src_file_id))
                    && !out.contains(&fid_nid)
                {
                    out.push(fid_nid);
                }
            }
            if !out.is_empty() {
                return out;
            }
        }
        if let Some(fid_nid) = self.real_id(RealNode::File(e.src_file_id)) {
            out.push(fid_nid);
        }
        out
    }

    fn enclosing_callable(&self, sym_id: i64) -> Option<i64> {
        let mut cur_parent = self.sym_by_id.get(&sym_id).and_then(|&i| self.symbols[i].parent_id);
        let mut hops = 0usize;
        while let Some(pid) = cur_parent {
            if hops >= MAX_PARENT_HOPS {
                break;
            }
            hops += 1;
            let &pidx = self.sym_by_id.get(&pid)?;
            let psym = &self.symbols[pidx];
            if is_callable(psym.kind) {
                return Some(psym.id);
            }
            cur_parent = psym.parent_id;
        }
        None
    }

    fn build_pass1(&mut self, edges: &[CompactEdge], exact_only: bool) {
        let ctors_by_parent = self.index_constructors_by_parent();
        let ctors_by_qname = self.index_constructors_by_qname();
        let shader_entries = self.index_shader_entries();

        // Connect shader files forward to their stage entries (and pure WGSL helper files to
        // their callables). GLSL helper files without `main()` do NOT fan out, so `#include`ing
        // a shared GLSL library never invents false paths to unused helpers inside it.
        for (&fid, syms) in &shader_entries {
            if let Some(file_nid) = self.real_id(RealNode::File(fid)) {
                for &(sym_id, start_line) in syms {
                    if let Some(sym_nid) = self.real_id(RealNode::Sym(sym_id)) {
                        self.add_real_edge(
                            file_nid,
                            sym_nid,
                            EdgeMeta {
                                src_file_id: fid,
                                line: start_line,
                                kind: HopKind::ShaderEntry,
                                confidence: Confidence::Exact,
                            },
                        );
                    }
                }
            }
        }

        // First call site of each (caller, constructed type) pair.
        let mut ctor_calls: HashMap<(u32, i64), EdgeMeta> = HashMap::new();

        for e in edges {
            let sources = self.compute_sources(e);
            if sources.is_empty() {
                continue;
            }
            match e.kind {
                EdgeKind::Calls | EdgeKind::ReadsUniform
                    if matches!(e.confidence, Confidence::Exact | Confidence::Local) =>
                {
                    let Some(dst_id) = e.dst_symbol_id else {
                        continue;
                    };
                    let Some(&dst_idx) = self.sym_by_id.get(&dst_id) else {
                        continue;
                    };
                    let dst_nid = match self.real_id(RealNode::Sym(dst_id)) {
                        Some(id) => id,
                        None => continue,
                    };
                    let hop_kind = if e.kind == EdgeKind::ReadsUniform {
                        HopKind::ReadsUniform
                    } else {
                        HopKind::Calls
                    };
                    let meta = EdgeMeta {
                        src_file_id: e.src_file_id,
                        line: e.line,
                        kind: hop_kind,
                        confidence: e.confidence,
                    };
                    for &src in &sources {
                        self.add_real_edge(src, dst_nid, meta);
                    }

                    // Extract needed info before mutating `self`.
                    let dst_kind = self.symbols[dst_idx].kind;
                    let dst_is_decl = self.symbols[dst_idx].is_declaration;
                    let dst_name = self.symbols[dst_idx].name.clone();
                    let dst_lang = self.symbols[dst_idx].language.clone();

                    // Constructor expansion for `Class | Struct` happens once per caller, below.
                    if matches!(dst_kind, SymbolKind::Class | SymbolKind::Struct) {
                        for &src in &sources {
                            let best = ctor_calls.entry((src, dst_id)).or_insert(meta);
                            let key = |m: &EdgeMeta| (m.confidence_rank(), m.src_file_id, m.line);
                            if key(&meta) < key(best) {
                                *best = meta;
                            }
                        }
                    }

                    // Dynamic / trait / prototype / module-shadow dispatch.
                    if !exact_only && (dst_is_decl || dst_kind == SymbolKind::Module) {
                        let tail = if !dst_name.is_empty() {
                            dst_name.as_str()
                        } else {
                            e.dst_name
                                .rsplit_once("::")
                                .map(|(_, t)| t)
                                .unwrap_or(e.dst_name.as_str())
                        };
                        if !tail.is_empty() {
                            let lg = LangGroup::from_lang(&dst_lang);
                            let hid = self.get_or_create_hub(lg, tail, false);
                            let hmeta = EdgeMeta {
                                src_file_id: e.src_file_id,
                                line: e.line,
                                kind: hop_kind,
                                confidence: Confidence::Ambiguous,
                            };
                            for &src in &sources {
                                self.add_hub_edge(src, hid, hmeta);
                            }
                        }
                    }
                }
                EdgeKind::IncludesFile => {
                    let Some(dst_fid) = e.dst_file_id else {
                        continue;
                    };
                    let Some(dst_nid) = self.real_id(RealNode::File(dst_fid)) else {
                        continue;
                    };
                    let meta = EdgeMeta {
                        src_file_id: e.src_file_id,
                        line: e.line,
                        kind: HopKind::IncludesFile,
                        confidence: e.confidence,
                    };
                    for &src in &sources {
                        self.add_real_edge(src, dst_nid, meta);
                    }
                }
                _ => {}
            }
        }

        let mut ctors_of: HashMap<i64, Vec<u32>> = HashMap::new();
        for ((src, type_id), meta) in ctor_calls {
            let ctors = ctors_of.entry(type_id).or_insert_with(|| {
                let ty = &self.symbols[self.sym_by_id[&type_id]];
                let mut ids = ctors_by_parent.get(&type_id).cloned().unwrap_or_default();
                if ids.is_empty() {
                    let lg = LangGroup::from_lang(&ty.language);
                    if let Some(named) = ctors_by_qname.get(&(lg, ty.qualified_name.clone())) {
                        ids.extend(named.iter().copied().filter(|id| {
                            self.sym_by_id.get(id).is_some_and(|&i| {
                                languages_compatible(&ty.language, &self.symbols[i].language)
                            })
                        }));
                    }
                }
                ids.sort_unstable();
                ids.dedup();
                ids.truncate(MAX_CTORS_PER_TYPE);
                ids.iter()
                    .filter_map(|&id| self.real_id(RealNode::Sym(id)))
                    .collect()
            });
            for ctor in ctors.clone() {
                self.add_real_edge(src, ctor, meta);
            }
        }

        self.finalize_reverse_and_sort();
    }

    fn extend_pass2(&mut self, edges: &[CompactEdge]) {
        for e in edges {
            if !matches!(e.kind, EdgeKind::Calls | EdgeKind::ReadsUniform) {
                continue;
            }
            if e.confidence == Confidence::External
                || !(e.confidence == Confidence::Ambiguous || e.dst_symbol_id.is_none())
            {
                continue;
            }
            if e.dst_name.is_empty() {
                continue;
            }
            let sources = self.compute_sources(e);
            if sources.is_empty() {
                continue;
            }
            let lg = match self.files_by_id.get(&e.src_file_id) {
                Some(f) => LangGroup::from_lang(&f.language),
                None => continue,
            };
            let hop_kind = if e.kind == EdgeKind::ReadsUniform {
                HopKind::ReadsUniform
            } else {
                HopKind::Calls
            };
            let meta = EdgeMeta {
                src_file_id: e.src_file_id,
                line: e.line,
                kind: hop_kind,
                confidence: Confidence::Ambiguous,
            };

            // Preserve already-resolved ambiguous target IDs (e.g. Rust inline `mod` calls
            // whose `qualified_name` lacks the `self::mod::` prefix in `dst_name`).
            if let Some(dst_id) = e.dst_symbol_id
                && let Some(&dst_idx) = self.sym_by_id.get(&dst_id)
                && is_callable(self.symbols[dst_idx].kind)
                && !self.symbols[dst_idx].is_declaration
                && let Some(&dst_nid) = self.node_ids.get(&RealNode::Sym(dst_id))
            {
                for &src in &sources {
                    self.add_real_edge(src, dst_nid, meta);
                }
            }

            let hid = self.get_or_create_hub(lg, &e.dst_name, true);
            if self.hub_targets[hid as usize].is_empty() {
                continue;
            }
            for &src in &sources {
                self.add_hub_edge(src, hid, meta);
            }
        }

        self.finalize_reverse_and_sort();
    }

    fn index_constructors_by_parent(&self) -> HashMap<i64, Vec<i64>> {
        let mut map: HashMap<i64, Vec<i64>> = HashMap::new();
        for sym in &self.symbols {
            if sym.is_declaration || !is_callable(sym.kind) {
                continue;
            }
            let Some(pid) = sym.parent_id else {
                continue;
            };
            let Some(&pidx) = self.sym_by_id.get(&pid) else {
                continue;
            };
            let parent = &self.symbols[pidx];
            if !matches!(parent.kind, SymbolKind::Class | SymbolKind::Struct) {
                continue;
            }
            if is_constructor_name(&sym.name, &parent.name) {
                map.entry(pid).or_default().push(sym.id);
            }
        }
        map
    }

    fn index_constructors_by_qname(&self) -> HashMap<(LangGroup, String), Vec<i64>> {
        let mut map: HashMap<(LangGroup, String), Vec<i64>> = HashMap::new();
        for sym in &self.symbols {
            if sym.is_declaration || !is_callable(sym.kind) {
                continue;
            }
            let Some((prefix, member)) = sym.qualified_name.rsplit_once("::") else {
                continue;
            };
            let type_tail = prefix.rsplit_once("::").map(|(_, t)| t).unwrap_or(prefix);
            if is_constructor_name(member, type_tail) {
                let lg = LangGroup::from_lang(&sym.language);
                map.entry((lg, prefix.to_string()))
                    .or_default()
                    .push(sym.id);
            }
        }
        map
    }

    fn index_shader_entries(&self) -> HashMap<i64, Vec<(i64, u32)>> {
        let mut stages: HashMap<i64, Vec<(i64, u32)>> = HashMap::new();
        let mut wgsl_callables: HashMap<i64, Vec<(i64, u32)>> = HashMap::new();
        for sym in &self.symbols {
            if !matches!(sym.language.as_str(), "wgsl" | "glsl") || sym.is_declaration {
                continue;
            }
            if sym.kind == SymbolKind::ShaderStage {
                stages
                    .entry(sym.file_id)
                    .or_default()
                    .push((sym.id, sym.start_line));
            } else if sym.language == "wgsl" && is_callable(sym.kind) {
                wgsl_callables
                    .entry(sym.file_id)
                    .or_default()
                    .push((sym.id, sym.start_line));
            }
        }
        for (fid, list) in wgsl_callables {
            stages.entry(fid).or_insert(list);
        }
        stages
    }

    fn compute_dist_to_goal(&self, goal_ids: &[u32], max_depth: usize) -> Vec<u16> {
        let n = self.nodes.len();
        let mut dist = vec![u16::MAX; n];
        let mut hub_visited = vec![false; self.hub_targets.len()];
        let mut queue = VecDeque::new();

        for &g in goal_ids {
            if dist[g as usize] == u16::MAX {
                dist[g as usize] = 0;
                queue.push_back(g);
            }
        }

        while let Some(v) = queue.pop_front() {
            let d = dist[v as usize];
            if d as usize >= max_depth {
                continue;
            }
            let next_d = d + 1;
            for &u in &self.in_real[v as usize] {
                if next_d < dist[u as usize] {
                    dist[u as usize] = next_d;
                    queue.push_back(u);
                }
            }
            for &h in &self.in_hub[v as usize] {
                if !hub_visited[h as usize] {
                    hub_visited[h as usize] = true;
                    for &u in &self.hub_sources[h as usize] {
                        if next_d < dist[u as usize] {
                            dist[u as usize] = next_d;
                            queue.push_back(u);
                        }
                    }
                }
            }
        }

        dist
    }

    fn shortest_path(
        &self,
        sources: &[u32],
        is_goal: &[bool],
        dist_to_goal: &[u16],
        max_hops: usize,
        blocked_nodes: &[bool],
        blocked_spur_edges: &HashSet<(u32, u32)>,
        remaining_work: &mut usize,
        budget_exhausted: &mut bool,
    ) -> Option<TracePath> {
        if max_hops == 0 || sources.is_empty() {
            return None;
        }
        let n = self.nodes.len();
        let mut best_dist = vec![(u16::MAX, u16::MAX); n];
        let mut parent: Vec<Option<(u32, EdgeMeta)>> = vec![None; n];
        let mut hub_visited = vec![false; self.hub_targets.len()];
        let mut is_source = vec![false; n];
        let mut heap: BinaryHeap<Reverse<SearchState>> = BinaryHeap::new();
        let mut best_goal: Option<(u16, u16, u32, u32, EdgeMeta)> = None;

        for &s in sources {
            is_source[s as usize] = true;
        }

        // Seed 1-hop expansion from all sources (`hops >= 1` strictly; never accept `hops == 0`).
        // Do NOT mark `hub_visited` during seed expansion so a blocked target on one start node
        // never suppresses the same hub for a sibling start node or later node.
        for &s in sources {
            if *remaining_work == 0 {
                *budget_exhausted = true;
                break;
            }
            *remaining_work -= 1;

            for edge in &self.out_real[s as usize] {
                if *remaining_work == 0 {
                    *budget_exhausted = true;
                    break;
                }
                *remaining_work -= 1;
                let v = edge.dst;
                if blocked_spur_edges.contains(&(s, v)) {
                    continue;
                }
                let ambig = u16::from(edge.meta.confidence == Confidence::Ambiguous);
                if is_goal[v as usize] {
                    let cand = (1, ambig, s, v, edge.meta);
                    if is_better_goal(cand, best_goal) {
                        best_goal = Some(cand);
                    }
                    continue;
                }
                if blocked_nodes[v as usize] || is_source[v as usize] {
                    continue;
                }
                let d_rem = dist_to_goal[v as usize];
                if d_rem == u16::MAX || 1 + (d_rem as usize) > max_hops {
                    continue;
                }
                if (1, ambig) < best_dist[v as usize] {
                    best_dist[v as usize] = (1, ambig);
                    parent[v as usize] = Some((s, edge.meta));
                    heap.push(Reverse(SearchState {
                        hops: 1,
                        ambig,
                        node: v,
                    }));
                }
            }
            if *budget_exhausted {
                break;
            }

            for hedge in &self.out_hub[s as usize] {
                for &v in &self.hub_targets[hedge.hub as usize] {
                    if *remaining_work == 0 {
                        *budget_exhausted = true;
                        break;
                    }
                    *remaining_work -= 1;
                    if blocked_spur_edges.contains(&(s, v)) {
                        continue;
                    }
                    if is_goal[v as usize] {
                        let cand = (1, 1, s, v, hedge.meta);
                        if is_better_goal(cand, best_goal) {
                            best_goal = Some(cand);
                        }
                        continue;
                    }
                    if blocked_nodes[v as usize] || is_source[v as usize] {
                        continue;
                    }
                    let d_rem = dist_to_goal[v as usize];
                    if d_rem == u16::MAX || 1 + (d_rem as usize) > max_hops {
                        continue;
                    }
                    if (1, 1) < best_dist[v as usize] {
                        best_dist[v as usize] = (1, 1);
                        parent[v as usize] = Some((s, hedge.meta));
                        heap.push(Reverse(SearchState {
                            hops: 1,
                            ambig: 1,
                            node: v,
                        }));
                    }
                }
                if *budget_exhausted {
                    break;
                }
            }
            if *budget_exhausted {
                break;
            }
        }

        while let Some(Reverse(state)) = heap.pop() {
            if *remaining_work == 0 {
                *budget_exhausted = true;
                break;
            }
            *remaining_work -= 1;

            if let Some((gh, ga, ..)) = best_goal
                && (state.hops, state.ambig) >= (gh, ga)
            {
                break;
            }

            let u = state.node;
            if (state.hops, state.ambig) != best_dist[u as usize] {
                continue;
            }
            let next_hops = state.hops.saturating_add(1);
            if next_hops as usize > max_hops {
                continue;
            }

            for edge in &self.out_real[u as usize] {
                if *remaining_work == 0 {
                    *budget_exhausted = true;
                    break;
                }
                *remaining_work -= 1;
                let v = edge.dst;
                let next_ambig = state
                    .ambig
                    .saturating_add(u16::from(edge.meta.confidence == Confidence::Ambiguous));
                if is_goal[v as usize] {
                    let cand = (next_hops, next_ambig, u, v, edge.meta);
                    if is_better_goal(cand, best_goal) {
                        best_goal = Some(cand);
                    }
                    continue;
                }
                if blocked_nodes[v as usize] || is_source[v as usize] {
                    continue;
                }
                let d_rem = dist_to_goal[v as usize];
                if d_rem == u16::MAX || (next_hops as usize) + (d_rem as usize) > max_hops {
                    continue;
                }
                if (next_hops, next_ambig) < best_dist[v as usize] {
                    best_dist[v as usize] = (next_hops, next_ambig);
                    parent[v as usize] = Some((u, edge.meta));
                    heap.push(Reverse(SearchState {
                        hops: next_hops,
                        ambig: next_ambig,
                        node: v,
                    }));
                }
            }
            if *budget_exhausted {
                break;
            }

            for hedge in &self.out_hub[u as usize] {
                if hub_visited[hedge.hub as usize] {
                    continue;
                }
                hub_visited[hedge.hub as usize] = true;
                let next_ambig = state.ambig.saturating_add(1);
                for &v in &self.hub_targets[hedge.hub as usize] {
                    if *remaining_work == 0 {
                        *budget_exhausted = true;
                        break;
                    }
                    *remaining_work -= 1;
                    if is_goal[v as usize] {
                        let cand = (next_hops, next_ambig, u, v, hedge.meta);
                        if is_better_goal(cand, best_goal) {
                            best_goal = Some(cand);
                        }
                        continue;
                    }
                    if blocked_nodes[v as usize] || is_source[v as usize] {
                        continue;
                    }
                    let d_rem = dist_to_goal[v as usize];
                    if d_rem == u16::MAX || (next_hops as usize) + (d_rem as usize) > max_hops {
                        continue;
                    }
                    if (next_hops, next_ambig) < best_dist[v as usize] {
                        best_dist[v as usize] = (next_hops, next_ambig);
                        parent[v as usize] = Some((u, hedge.meta));
                        heap.push(Reverse(SearchState {
                            hops: next_hops,
                            ambig: next_ambig,
                            node: v,
                        }));
                    }
                }
                if *budget_exhausted {
                    break;
                }
            }
            if *budget_exhausted {
                break;
            }
        }

        let (hops_count, ambig_hops, last_u, goal_v, last_meta) = best_goal?;
        let mut nodes = Vec::with_capacity(hops_count as usize + 1);
        let mut hops = Vec::with_capacity(hops_count as usize);
        nodes.push(goal_v);
        hops.push(last_meta);

        let mut cur = last_u;
        let mut guard = 0usize;
        while !is_source[cur as usize] {
            if guard > max_hops {
                return None;
            }
            guard += 1;
            let (prev, meta) = parent[cur as usize]?;
            nodes.push(cur);
            hops.push(meta);
            cur = prev;
        }
        nodes.push(cur);
        nodes.reverse();
        hops.reverse();

        Some(TracePath {
            hops_count,
            ambig_hops,
            nodes,
            hops,
        })
    }

    fn find_k_paths(
        &self,
        start_ids: &[u32],
        goal_ids: &[u32],
        max_depth: usize,
        max_paths: usize,
        remaining_work: &mut usize,
    ) -> (Vec<TracePath>, bool) {
        if start_ids.is_empty() || goal_ids.is_empty() || max_depth == 0 || max_paths == 0 {
            return (Vec::new(), false);
        }

        let n = self.nodes.len();
        let mut is_goal = vec![false; n];
        for &g in goal_ids {
            is_goal[g as usize] = true;
        }

        let dist_to_goal = self.compute_dist_to_goal(goal_ids, max_depth);
        let mut budget_exhausted = false;
        let empty_blocked = vec![false; n];
        let empty_edges: HashSet<(u32, u32)> = HashSet::new();

        let Some(first) = self.shortest_path(
            start_ids,
            &is_goal,
            &dist_to_goal,
            max_depth,
            &empty_blocked,
            &empty_edges,
            remaining_work,
            &mut budget_exhausted,
        ) else {
            return (Vec::new(), budget_exhausted);
        };

        let mut found: Vec<TracePath> = Vec::with_capacity(max_paths);
        let mut seen_sigs: HashSet<Vec<u32>> = HashSet::new();
        let mut candidates: BinaryHeap<Reverse<TracePath>> = BinaryHeap::new();

        seen_sigs.insert(first.nodes.clone());
        found.push(first);

        let mut blocked_nodes = vec![false; n];
        let mut blocked_edges: HashSet<(u32, u32)> = HashSet::new();

        while found.len() < max_paths && !budget_exhausted {
            let prev = found.last().unwrap().clone();
            let spur_limit = prev.nodes.len().saturating_sub(1);

            for i in 0..spur_limit {
                if budget_exhausted {
                    break;
                }
                let prefix = &prev.nodes[..=i];
                let rem_hops = max_depth.saturating_sub(i);
                if rem_hops == 0 {
                    break;
                }

                blocked_edges.clear();
                for &bn in &prev.nodes[..i] {
                    blocked_nodes[bn as usize] = true;
                }

                let sources: &[u32] = if i == 0 {
                    for p in &found {
                        if p.nodes.len() > 1 {
                            blocked_edges.insert((p.nodes[0], p.nodes[1]));
                        }
                    }
                    start_ids
                } else {
                    let spur_node = prev.nodes[i];
                    for p in &found {
                        if p.nodes.len() > i + 1 && p.nodes[..=i] == *prefix {
                            blocked_edges.insert((spur_node, p.nodes[i + 1]));
                        }
                    }
                    std::slice::from_ref(&prev.nodes[i])
                };

                if let Some(suffix) = self.shortest_path(
                    sources,
                    &is_goal,
                    &dist_to_goal,
                    rem_hops,
                    &blocked_nodes,
                    &blocked_edges,
                    remaining_work,
                    &mut budget_exhausted,
                ) {
                    let mut total_nodes = Vec::with_capacity(i + suffix.nodes.len());
                    total_nodes.extend_from_slice(&prev.nodes[..i]);
                    total_nodes.extend_from_slice(&suffix.nodes);

                    if !seen_sigs.contains(&total_nodes) && is_loopless_path(&total_nodes) {
                        let mut total_hops = Vec::with_capacity(i + suffix.hops.len());
                        total_hops.extend_from_slice(&prev.hops[..i]);
                        total_hops.extend_from_slice(&suffix.hops);

                        let hops_count = total_hops.len() as u16;
                        let ambig_hops = total_hops
                            .iter()
                            .filter(|h| h.confidence == Confidence::Ambiguous)
                            .count() as u16;

                        let full = TracePath {
                            hops_count,
                            ambig_hops,
                            nodes: total_nodes.clone(),
                            hops: total_hops,
                        };
                        seen_sigs.insert(total_nodes);
                        candidates.push(Reverse(full));
                    }
                }

                for &bn in &prev.nodes[..i] {
                    blocked_nodes[bn as usize] = false;
                }
            }

            if let Some(Reverse(next_best)) = candidates.pop() {
                found.push(next_best);
            } else {
                break;
            }
        }

        (found, budget_exhausted)
    }
}

fn is_callable(kind: SymbolKind) -> bool {
    matches!(
        kind,
        SymbolKind::Function | SymbolKind::Method | SymbolKind::ShaderStage
    )
}

fn is_constructor_name(member_name: &str, type_name: &str) -> bool {
    member_name == "constructor" || member_name == "__init__" || member_name == type_name
}

fn is_better_goal(
    cand: (u16, u16, u32, u32, EdgeMeta),
    cur: Option<(u16, u16, u32, u32, EdgeMeta)>,
) -> bool {
    match cur {
        None => true,
        Some(prev) => (
            cand.0,
            cand.1,
            u8::from(cand.2 == cand.3),
            cand.2,
            cand.3,
        ) < (
            prev.0,
            prev.1,
            u8::from(prev.2 == prev.3),
            prev.2,
            prev.3,
        ),
    }
}

/// Ensures no real node repeats inside a path, except allowing `first == last` for cycles.
fn is_loopless_path(nodes: &[u32]) -> bool {
    let mut seen: HashSet<u32> = HashSet::with_capacity(nodes.len());
    let last_idx = nodes.len().saturating_sub(1);
    for (idx, &n) in nodes.iter().enumerate() {
        if !seen.insert(n) {
            return idx == last_idx && idx > 0 && n == nodes[0];
        }
    }
    true
}

fn split_file_and_symbol(target: &str) -> Option<(&str, &str)> {
    let bytes = target.as_bytes();
    for i in 0..bytes.len() {
        if bytes[i] == b':' {
            let prev_colon = i > 0 && bytes[i - 1] == b':';
            let next_colon = i + 1 < bytes.len() && bytes[i + 1] == b':';
            if !prev_colon && !next_colon {
                let lhs = &target[..i];
                let rhs = &target[i + 1..];
                if !lhs.is_empty() && !rhs.is_empty() {
                    return Some((lhs, rhs));
                }
            }
        }
    }
    None
}

fn filter_symbol_matches(mut matches: Vec<SymbolRecord>) -> Vec<SymbolRecord> {
    if matches.len() > 1 {
        let defs: Vec<SymbolRecord> = matches
            .iter()
            .filter(|s| !s.is_declaration)
            .cloned()
            .collect();
        if !defs.is_empty() {
            matches = defs;
        }
    }
    if matches.len() > 1 {
        let non_container: Vec<SymbolRecord> = matches
            .iter()
            .filter(|s| !matches!(s.kind, SymbolKind::Impl | SymbolKind::Module))
            .cloned()
            .collect();
        if !non_container.is_empty() {
            matches = non_container;
        }
    }
    matches
}

fn bail_ambiguous_symbols(label: &str, spec: &str, matches: &[SymbolRecord]) -> anyhow::Error {
    let mut msg = format!(
        "ambiguous {label} target '{}' ({} matches); specify #id or file:name:\n",
        sanitize_inline(spec),
        matches.len()
    );
    for s in matches.iter().take(12) {
        let _ = writeln!(
            msg,
            "  #{} | {} | {}:L{}-L{} | {}",
            s.id,
            s.kind.as_str(),
            sanitize_explore_label(&s.file_path),
            s.start_line,
            s.end_line,
            sanitize_explore_label(&s.qualified_name)
        );
    }
    if matches.len() > 12 {
        let _ = writeln!(msg, "  ... and {} more", matches.len() - 12);
    }
    anyhow::anyhow!(msg)
}

fn is_container(kind: SymbolKind) -> bool {
    matches!(
        kind,
        SymbolKind::Struct
            | SymbolKind::Class
            | SymbolKind::Enum
            | SymbolKind::Trait
            | SymbolKind::Interface
            | SymbolKind::Impl
            | SymbolKind::Module
    )
}

fn expand_symbol_endpoints(
    matched: &[SymbolRecord],
    all_symbols: &[SymbolRecord],
) -> Vec<RealNode> {
    let mut nodes: Vec<RealNode> = matched.iter().map(|s| RealNode::Sym(s.id)).collect();
    let containers: Vec<&SymbolRecord> = matched.iter().filter(|s| is_container(s.kind)).collect();
    if containers.is_empty() {
        return nodes;
    }

    let sym_by_id: HashMap<i64, &SymbolRecord> = all_symbols.iter().map(|s| (s.id, s)).collect();
    let container_ids: HashSet<i64> = containers.iter().map(|c| c.id).collect();
    let owner_containers: Vec<&SymbolRecord> = containers
        .iter()
        .copied()
        .filter(|c| {
            !matches!(c.kind, SymbolKind::Impl | SymbolKind::Module)
                && matches!(c.language.as_str(), "rust" | "cpp")
        })
        .collect();

    // Files declaring another type of the same name: its methods belong to that type. Files that
    // also declare a matched type are kept, the qualified name decides there.
    let own_types: HashSet<(i64, &str)> =
        owner_containers.iter().map(|c| (c.file_id, c.name.as_str())).collect();
    let other_types: HashSet<(i64, &str)> = all_symbols
        .iter()
        .filter(|s| {
            is_container(s.kind)
                && !matches!(s.kind, SymbolKind::Impl | SymbolKind::Module)
                && !s.is_declaration
                && !container_ids.contains(&s.id)
        })
        .map(|s| (s.file_id, s.name.as_str()))
        .filter(|key| !own_types.contains(key))
        .collect();

    // Out-of-line Rust `mod foo;` declarations map to `<base>/foo.rs` or `<base>/foo/mod.rs`.
    let mut mod_files: HashSet<String> = HashSet::new();
    let parents: HashSet<i64> = all_symbols.iter().filter_map(|s| s.parent_id).collect();
    for c in &containers {
        // A module with children is inline (`mod foo { ... }`) and has no file of its own.
        if c.language == "rust" && c.kind == SymbolKind::Module && !parents.contains(&c.id) {
            let (dir, fname) = c
                .file_path
                .rsplit_once('/')
                .unwrap_or(("", c.file_path.as_str()));
            // Every file directly in these folders is a crate root of its own.
            let is_crate_root = matches!(
                dir.rsplit('/').next(),
                Some("bin" | "tests" | "benches" | "examples")
            );
            let mod_base = if is_crate_root || matches!(fname, "lib.rs" | "main.rs" | "mod.rs") {
                dir.to_string()
            } else {
                let stem = fname.strip_suffix(".rs").unwrap_or(fname);
                if dir.is_empty() {
                    stem.to_string()
                } else {
                    format!("{dir}/{stem}")
                }
            };
            if mod_base.is_empty() {
                mod_files.insert(format!("{}.rs", c.name));
                mod_files.insert(format!("{}/mod.rs", c.name));
            } else {
                mod_files.insert(format!("{mod_base}/{}.rs", c.name));
                mod_files.insert(format!("{mod_base}/{}/mod.rs", c.name));
            }
        }
    }

    for m in all_symbols {
        if !is_callable(m.kind) {
            continue;
        }
        let mut include = false;
        let mut cur = m.parent_id;
        for _ in 0..MAX_PARENT_HOPS {
            let Some(pid) = cur else { break };
            if container_ids.contains(&pid) {
                include = true;
                break;
            }
            cur = sym_by_id.get(&pid).and_then(|p| p.parent_id);
        }
        if !include && m.language == "rust" && mod_files.contains(&m.file_path) {
            include = true;
        }
        if !include
            && !owner_containers.is_empty()
            && let Some((owner, _)) = m.qualified_name.rsplit_once("::")
            && !other_types.contains(&(m.file_id, owner.rsplit("::").next().unwrap_or(owner)))
        {
            for c in &owner_containers {
                if !languages_compatible(&c.language, &m.language) {
                    continue;
                }
                let qn_match = if c.qualified_name.contains("::") {
                    owner == c.qualified_name
                        || owner.ends_with(&format!("::{}", c.qualified_name))
                } else {
                    owner == c.name
                };
                if qn_match {
                    include = true;
                    break;
                }
            }
        }
        if include {
            nodes.push(RealNode::Sym(m.id));
        }
    }

    nodes.sort_unstable();
    nodes.dedup();
    nodes
}

fn resolve_endpoints(
    db: &Database,
    all_symbols: &[SymbolRecord],
    spec: &str,
    label: &str,
    expand_file_callables: bool,
) -> Result<EndpointSet> {
    let spec = spec.trim();
    if spec.is_empty() {
        bail!("empty '{label}' target");
    }

    // Pure ASCII digits with optional leading '#' -> symbol ID.
    let id_str = spec.strip_prefix('#').unwrap_or(spec);
    if !id_str.is_empty() && id_str.chars().all(|c| c.is_ascii_digit()) {
        let id: i64 = id_str
            .parse()
            .with_context(|| format!("invalid {label} symbol id: {}", sanitize_inline(spec)))?;
        let sym = db.get_symbol_by_id(id)?.with_context(|| {
            format!(
                "no {label} symbol found with id #{id} (IDs change when a file is reindexed; prefer file:symbol)"
            )
        })?;
        let ep_label = sanitize_explore_label(&sym.qualified_name);
        let nodes = expand_symbol_endpoints(&[sym], all_symbols);
        return Ok(EndpointSet {
            label: ep_label,
            nodes,
        });
    }

    // Single ':' (not '::') -> file_suffix:symbol_name.
    if let Some((file_suffix, sym_name)) = split_file_and_symbol(spec) {
        let matches = filter_symbol_matches(db.find_symbols_by_name(sym_name, Some(file_suffix))?);
        if matches.is_empty() {
            bail!(
                "no {label} symbol found matching '{}'",
                sanitize_inline(spec)
            );
        }
        if matches.len() > MAX_ENDPOINT_MATCHES {
            return Err(bail_ambiguous_symbols(label, spec, &matches));
        }
        let ep_label = if matches.len() == 1 {
            sanitize_explore_label(&matches[0].qualified_name)
        } else {
            format!("{} ({} matches)", sanitize_explore_label(spec), matches.len())
        };
        let nodes = expand_symbol_endpoints(&matches, all_symbols);
        return Ok(EndpointSet {
            nodes,
            label: ep_label,
        });
    }

    let sym_matches = filter_symbol_matches(db.find_symbols_by_name(spec, None)?);
    let file_matches = db.find_files_matching(spec)?;

    if file_matches.len() == 1
        && (spec.contains('/') || spec.contains('.') || sym_matches.is_empty())
    {
        let file = &file_matches[0];
        let mut nodes = vec![RealNode::File(file.id)];
        if expand_file_callables {
            for s in all_symbols {
                if s.file_id == file.id && is_callable(s.kind) {
                    nodes.push(RealNode::Sym(s.id));
                }
            }
        }
        return Ok(EndpointSet {
            nodes,
            label: sanitize_explore_label(&file.path),
        });
    }

    if !sym_matches.is_empty() {
        if sym_matches.len() > MAX_ENDPOINT_MATCHES {
            return Err(bail_ambiguous_symbols(label, spec, &sym_matches));
        }
        let ep_label = if sym_matches.len() == 1 {
            sanitize_explore_label(&sym_matches[0].qualified_name)
        } else {
            format!(
                "{} ({} matches)",
                sanitize_explore_label(spec),
                sym_matches.len()
            )
        };
        let nodes = expand_symbol_endpoints(&sym_matches, all_symbols);
        return Ok(EndpointSet {
            nodes,
            label: ep_label,
        });
    }

    if file_matches.len() > 1 {
        bail!(
            "ambiguous {label} file target '{}' ({} matches); specify a longer path suffix",
            sanitize_inline(spec),
            file_matches.len()
        );
    }

    bail!("no symbol or file found matching '{}'", sanitize_inline(spec))
}

struct SnippetCache {
    contents: HashMap<i64, (String, Vec<usize>)>,
    failed: HashSet<i64>,
    total_bytes: usize,
}

impl SnippetCache {
    fn new() -> Self {
        Self {
            contents: HashMap::new(),
            failed: HashSet::new(),
            total_bytes: 0,
        }
    }

    fn get_line(
        &mut self,
        repo_root: &Path,
        files_by_id: &HashMap<i64, FileMeta>,
        file_id: i64,
        line_1based: u32,
    ) -> Option<String> {
        if line_1based == 0 || self.failed.contains(&file_id) {
            return None;
        }
        if !self.contents.contains_key(&file_id) {
            let meta = files_by_id.get(&file_id)?;
            match read_confined_file(repo_root, &meta.path) {
                Ok(ConfinedRead::Content(text)) => {
                    if self.total_bytes.saturating_add(text.len()) > TRACE_MAX_SNIPPET_CACHE_BYTES {
                        self.failed.insert(file_id);
                        return None;
                    }
                    let mut starts = vec![0usize];
                    for (i, b) in text.bytes().enumerate() {
                        if b == b'\n' {
                            starts.push(i + 1);
                        }
                    }
                    self.total_bytes += text.len();
                    self.contents.insert(file_id, (text, starts));
                }
                Ok(ConfinedRead::Unavailable(_)) | Err(_) => {
                    self.failed.insert(file_id);
                    return None;
                }
            }
        }
        let (text, starts) = self.contents.get(&file_id)?;
        let idx = (line_1based as usize).checked_sub(1)?;
        let &start = starts.get(idx)?;
        let end = starts
            .get(idx + 1)
            .map(|&s| s.saturating_sub(1))
            .unwrap_or(text.len())
            .max(start);
        let slice = text.get(start..end)?.trim();
        Some(truncate_chars(
            &sanitize_code_line(slice),
            TRACE_MAX_SNIPPET_CHARS,
        ))
    }
}

fn push_line(out: &mut String, line: &str, truncated: &mut bool) -> bool {
    let sep = usize::from(!out.is_empty());
    let needed = sep + line.len();
    if out.len() + needed > TRACE_MAX_TOTAL_BYTES.saturating_sub(TRUNCATION_NOTICE.len()) {
        *truncated = true;
        return false;
    }
    if sep == 1 {
        out.push('\n');
    }
    out.push_str(line);
    true
}

fn format_node_line(graph: &GraphData, nid: u32) -> String {
    if let Some(sym) = graph.sym_by_node(nid) {
        format!(
            "  #{} | {:<6} | {}:L{} | {}",
            sym.id,
            sym.kind.as_str(),
            sanitize_explore_label(&sym.file_path),
            sym.start_line,
            sanitize_explore_label(&sym.qualified_name)
        )
    } else if let Some(file) = graph.file_by_node(nid) {
        format!("  file   | {}", sanitize_explore_label(&file.path))
    } else {
        "  (unknown node)".to_string()
    }
}

fn format_output(
    graph: &GraphData,
    repo_root: &Path,
    from_label: &str,
    to_label: &str,
    paths: &[TracePath],
    max_depth: usize,
    opts: TraceOptions,
    used_fallback: bool,
    budget_exhausted: bool,
) -> String {
    let mut out = String::new();
    let mut truncated = false;

    if paths.is_empty() {
        let header = format!(
            "No path found from {from_label} to {to_label} within depth {max_depth}."
        );
        let _ = push_line(&mut out, &header, &mut truncated);
        if opts.exact_only {
            let _ = push_line(
                &mut out,
                "  Hint: omit --exact or increase --max-depth.",
                &mut truncated,
            );
        } else if max_depth < 15 {
            let _ = push_line(
                &mut out,
                "  Hint: try increasing --max-depth (up to 15).",
                &mut truncated,
            );
        }
        if budget_exhausted {
            let _ = push_line(
                &mut out,
                "  Note: search budget reached before exploring all paths.",
                &mut truncated,
            );
        }
        if truncated {
            out.push_str(TRUNCATION_NOTICE);
        }
        return out;
    }

    let mut tags = format!("found {} path(s), max_depth={max_depth}", paths.len());
    if opts.exact_only {
        tags.push_str(", exact only");
    }
    if used_fallback {
        tags.push_str(", fallback: includes ambiguous homonyms");
    }
    if budget_exhausted {
        tags.push_str(", search budget reached");
    }
    let header = format!("Trace from {from_label} to {to_label} ({tags}):");
    let _ = push_line(&mut out, &header, &mut truncated);

    let mut snippet_cache = SnippetCache::new();

    for (p_idx, path) in paths.iter().enumerate() {
        if truncated {
            break;
        }
        let hop_word = if path.hops_count == 1 { "hop" } else { "hops" };
        let qual = if path.ambig_hops == 0 {
            "exact".to_string()
        } else {
            format!("{} ambiguous", path.ambig_hops)
        };
        let path_header = format!("Path {} ({} {hop_word}, {qual}):", p_idx + 1, path.hops_count);
        if !push_line(&mut out, &path_header, &mut truncated) {
            break;
        }

        for (i, &nid) in path.nodes.iter().enumerate() {
            let node_line = format_node_line(graph, nid);
            if !push_line(&mut out, &node_line, &mut truncated) {
                break;
            }
            if i < path.hops.len() {
                let hop = path.hops[i];
                let edge_line = if hop.line > 0 {
                    format!(
                        "    --[{}, L{}, {}]-->",
                        hop.kind.as_str(),
                        hop.line,
                        hop.confidence.as_str()
                    )
                } else {
                    format!(
                        "    --[{}, {}]-->",
                        hop.kind.as_str(),
                        hop.confidence.as_str()
                    )
                };
                if !push_line(&mut out, &edge_line, &mut truncated) {
                    break;
                }
                if opts.snippets && hop.line > 0 {
                    let snippet_line = match snippet_cache.get_line(
                        repo_root,
                        &graph.files_by_id,
                        hop.src_file_id,
                        hop.line,
                    ) {
                        Some(s) => format!("      | {s}"),
                        None => "      | (source unavailable)".to_string(),
                    };
                    if !push_line(&mut out, &snippet_line, &mut truncated) {
                        break;
                    }
                }
            }
        }
    }

    if truncated {
        out.push_str(TRUNCATION_NOTICE);
    }
    out
}

pub fn cmd_trace(
    db: &Database,
    repo_root: &Path,
    from: &str,
    to: &str,
    opts: TraceOptions,
) -> Result<String> {
    let max_depth = opts.max_depth.clamp(1, 15);
    let max_paths = opts.max_paths.clamp(1, 10);

    let snapshot = db.read_snapshot()?;
    let files = db.get_all_files()?;
    let symbols = db.all_symbols()?;
    let edges = db.all_edges_compact()?;

    let from_ep = resolve_endpoints(db, &symbols, from, "from", true)?;
    let to_ep = resolve_endpoints(db, &symbols, to, "to", true)?;
    drop(snapshot);

    let mut graph = GraphData::new(symbols, files);
    graph.build_pass1(&edges, opts.exact_only);

    let mut start_ids: Vec<u32> = from_ep
        .nodes
        .iter()
        .filter_map(|&rn| graph.real_id(rn))
        .collect();
    start_ids.sort_unstable();
    start_ids.dedup();

    let mut goal_ids: Vec<u32> = to_ep
        .nodes
        .iter()
        .filter_map(|&rn| graph.real_id(rn))
        .collect();
    goal_ids.sort_unstable();
    goal_ids.dedup();

    let mut remaining_work = MAX_TOTAL_BFS_WORK;
    let (mut paths, mut budget_exhausted) =
        graph.find_k_paths(&start_ids, &goal_ids, max_depth, max_paths, &mut remaining_work);
    let mut used_fallback = false;

    if paths.is_empty() && !opts.exact_only && !budget_exhausted {
        graph.extend_pass2(&edges);
        let (p2_paths, p2_exhausted) =
            graph.find_k_paths(&start_ids, &goal_ids, max_depth, max_paths, &mut remaining_work);
        budget_exhausted |= p2_exhausted;
        if !p2_paths.is_empty() {
            paths = p2_paths;
            used_fallback = true;
        }
    }

    Ok(format_output(
        &graph,
        repo_root,
        &from_ep.label,
        &to_ep.label,
        &paths,
        max_depth,
        opts,
        used_fallback,
        budget_exhausted,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::db::PendingFileUpdate;
    use crate::model::{ExtractedEdge, ExtractedFile, ExtractedSymbol, Language};
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::time::{Duration, Instant};

    struct TempRepo {
        root: PathBuf,
    }

    impl TempRepo {
        fn new(label: &str) -> Self {
            static COUNTER: AtomicU64 = AtomicU64::new(0);
            let id = COUNTER.fetch_add(1, Ordering::Relaxed);
            let root = std::env::temp_dir().join(format!(
                "cairn_trace_test_{}_{}_{}",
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

    fn make_fn_sym(name: &str, qname: &str, line: u32) -> ExtractedSymbol {
        ExtractedSymbol {
            parent_index: None,
            kind: SymbolKind::Function,
            name: name.to_string(),
            qualified_name: qname.to_string(),
            signature: format!("fn {name}()"),
            doc: String::new(),
            start_line: line,
            end_line: line + 1,
            is_declaration: false,
        }
    }

    #[test]
    fn multi_hop_cross_file_chain_with_snippets() {
        let repo = TempRepo::new("multihop_snippets");
        repo.write(
            "src/main.rs",
            "mod runner;\nfn main() {\n    runner::run_job();\n}\n",
        );
        repo.write(
            "src/runner.rs",
            "mod worker;\npub fn run_job() {\n    worker::do_work();\n}\n",
        );
        repo.write("src/worker.rs", "pub fn do_work() {}\n");

        let db = repo.index();
        let out = cmd_trace(
            &db,
            &repo.root,
            "main",
            "do_work",
            TraceOptions {
                snippets: true,
                ..Default::default()
            },
        )
        .unwrap();

        assert!(out.contains("found 1 path(s)"), "unexpected:\n{out}");
        assert!(out.contains("Path 1 (2 hops, exact):"), "unexpected:\n{out}");
        assert!(out.contains("src/main.rs"), "unexpected:\n{out}");
        assert!(out.contains("src/runner.rs"), "unexpected:\n{out}");
        assert!(out.contains("src/worker.rs"), "unexpected:\n{out}");
        assert!(out.contains("runner::run_job();"), "missing snippet:\n{out}");
        assert!(out.contains("worker::do_work();"), "missing snippet:\n{out}");
    }

    #[test]
    fn multiple_distinct_paths_ordered_shortest_first_deterministic() {
        let repo = TempRepo::new("multi_paths");
        repo.write(
            "src/lib.rs",
            r#"
fn start() {
    mid_a();
    target();
}
fn mid_a() {
    target();
    mid_b();
}
fn mid_b() {
    target();
}
fn target() {}
"#,
        );

        let db = repo.index();
        let opts = TraceOptions {
            max_paths: 3,
            max_depth: 6,
            ..Default::default()
        };
        let out1 = cmd_trace(&db, &repo.root, "start", "target", opts).unwrap();
        let out2 = cmd_trace(&db, &repo.root, "start", "target", opts).unwrap();

        assert_eq!(out1, out2, "output must be deterministic");
        assert!(out1.contains("found 3 path(s)"), "unexpected:\n{out1}");
        assert!(out1.contains("Path 1 (1 hop, exact):"), "unexpected:\n{out1}");
        assert!(out1.contains("Path 2 (2 hops, exact):"), "unexpected:\n{out1}");
        assert!(out1.contains("Path 3 (3 hops, exact):"), "unexpected:\n{out1}");
    }

    #[test]
    fn recursion_self_mutual_and_non_recursive() {
        let repo = TempRepo::new("recursion");
        repo.write(
            "src/lib.rs",
            r#"
fn self_rec(n: u32) {
    if n > 0 {
        self_rec(n - 1);
    }
}
fn mut_a(n: u32) {
    if n > 0 {
        mut_b(n - 1);
    }
}
fn mut_b(n: u32) {
    mut_a(n);
}
fn leaf() {}
"#,
        );

        let db = repo.index();
        let self_out =
            cmd_trace(&db, &repo.root, "self_rec", "self_rec", TraceOptions::default()).unwrap();
        assert!(
            self_out.contains("Path 1 (1 hop, exact):"),
            "self recursion:\n{self_out}"
        );

        let mut_out =
            cmd_trace(&db, &repo.root, "mut_a", "mut_a", TraceOptions::default()).unwrap();
        assert!(
            mut_out.contains("Path 1 (2 hops, exact):"),
            "mutual recursion:\n{mut_out}"
        );
        assert!(mut_out.contains("mut_b"), "mutual recursion missing b:\n{mut_out}");

        let leaf_out = cmd_trace(&db, &repo.root, "leaf", "leaf", TraceOptions::default()).unwrap();
        assert!(
            leaf_out.contains("No path found"),
            "leaf should have no path:\n{leaf_out}"
        );
    }

    #[test]
    fn multi_match_homonym_endpoints_and_delegation() {
        let repo = TempRepo::new("homonyms");
        repo.write(
            "src/main.rs",
            "mod a;\nmod b;\nfn main() {\n    b::cmd_dead();\n}\n",
        );
        repo.write("src/a.rs", "pub fn cmd_dead() {}\n");
        repo.write("src/b.rs", "pub fn cmd_dead() {}\n");
        repo.write(
            "src/measure.rs",
            r#"
struct Inner;
impl Inner {
    fn measure(&self) -> usize { 0 }
}
struct Outer(Inner);
impl Outer {
    fn measure(&self) -> usize { self.0.measure() }
}
"#,
        );

        let db = repo.index();
        let out = cmd_trace(&db, &repo.root, "main", "cmd_dead", TraceOptions::default()).unwrap();
        assert!(out.contains("found 1 path(s)"), "homonym goal:\n{out}");
        assert!(out.contains("src/b.rs"), "expected b::cmd_dead:\n{out}");

        let len_out = cmd_trace(&db, &repo.root, "measure", "measure", TraceOptions::default()).unwrap();
        assert!(len_out.contains("Path 1 (1 hop"), "measure delegation:\n{len_out}");
        assert!(len_out.contains("Outer::measure"), "missing Outer::measure:\n{len_out}");
        assert!(len_out.contains("Inner::measure"), "missing Inner::measure:\n{len_out}");
    }

    #[test]
    fn false_path_immunity_for_ts_imports() {
        let repo = TempRepo::new("ts_false_path");
        repo.write(
            "src/a.ts",
            "import { used } from './b';\nexport function fn_a() { return used(); }\n",
        );
        repo.write(
            "src/b.ts",
            "export function used() { return 1; }\nexport function fn_b() { return 2; }\n",
        );

        let db = repo.index();
        let out = cmd_trace(&db, &repo.root, "fn_a", "fn_b", TraceOptions::default()).unwrap();
        assert!(
            out.contains("No path found"),
            "must not invent false path through TS import:\n{out}"
        );
    }

    #[test]
    fn cross_language_rust_include_wgsl_chain() {
        let repo = TempRepo::new("rust_wgsl");
        repo.write(
            "src/render.rs",
            "fn setup() {\n    let _s = include_str!(\"../shaders/peint.wgsl\");\n}\n",
        );
        repo.write(
            "shaders/peint.wgsl",
            r#"
fn painted_incidence() -> f32 {
    return 1.0;
}

@fragment
fn fs_main() -> @location(0) vec4<f32> {
    let v = painted_incidence();
    return vec4<f32>(v, v, v, 1.0);
}
"#,
        );

        let db = repo.index();
        let out =
            cmd_trace(&db, &repo.root, "setup", "painted_incidence", TraceOptions::default())
                .unwrap();
        assert!(out.contains("Path 1 (3 hops, exact):"), "wgsl chain:\n{out}");
        assert!(out.contains("shaders/peint.wgsl"), "missing wgsl file:\n{out}");
        assert!(out.contains("fs_main"), "missing shader stage:\n{out}");
        assert!(
            out.contains("painted_incidence"),
            "missing wgsl helper:\n{out}"
        );
    }

    #[test]
    fn trait_dynamic_dispatch_and_exact_only_flag() {
        let repo = TempRepo::new("trait_dispatch");
        repo.write(
            "src/lib.rs",
            r#"
trait LanguageExtractor {
    fn extract(&self);
}

struct RustExtractor;
impl LanguageExtractor for RustExtractor {
    fn extract(&self) {}
}

struct PythonExtractor;
impl LanguageExtractor for PythonExtractor {
    fn extract(&self) {}
}

fn run_extract(ext: &dyn LanguageExtractor) {
    ext.extract();
}
"#,
        );

        let db = repo.index();
        let out = cmd_trace(
            &db,
            &repo.root,
            "run_extract",
            "RustExtractor::extract",
            TraceOptions::default(),
        )
        .unwrap();
        assert!(
            out.contains("found 1 path(s)") && out.contains("ambiguous"),
            "expected dynamic dispatch path:\n{out}"
        );

        let exact_out = cmd_trace(
            &db,
            &repo.root,
            "run_extract",
            "RustExtractor::extract",
            TraceOptions {
                exact_only: true,
                ..Default::default()
            },
        )
        .unwrap();
        assert!(
            exact_out.contains("No path found"),
            "exact_only must exclude dynamic/ambiguous hops:\n{exact_out}"
        );
    }

    #[test]
    fn class_constructor_chaining() {
        let repo = TempRepo::new("ctor_chain");
        repo.write(
            "src/store.js",
            r#"
function open_db() {
    return {};
}

class Store {
    constructor() {
        open_db();
    }
}

export function caller() {
    return new Store();
}
"#,
        );

        let db = repo.index();
        let out = cmd_trace(&db, &repo.root, "caller", "open_db", TraceOptions::default()).unwrap();
        assert!(out.contains("found 1 path(s)"), "ctor chain:\n{out}");
        assert!(
            out.contains("Store::constructor"),
            "missing constructor:\n{out}"
        );
    }

    #[test]
    fn adversarial_30_level_diamond_fast_and_distinct() {
        let mut db = Database::open_in_memory().unwrap();
        let mut syms = Vec::new();
        let mut edges = Vec::new();

        syms.push(make_fn_sym("start", "start", 1));
        for level in 0..30u32 {
            let a_name = format!("n_{level}_a");
            let b_name = format!("n_{level}_b");
            let a_idx = syms.len();
            syms.push(make_fn_sym(&a_name, &a_name, level * 4 + 3));
            let b_idx = syms.len();
            syms.push(make_fn_sym(&b_name, &b_name, level * 4 + 5));

            if level == 0 {
                edges.push(ExtractedEdge {
                    src_symbol_index: Some(0),
                    dst_name: a_name,
                    kind: EdgeKind::Calls,
                    line: 2,
                    receiver: None,
                });
                edges.push(ExtractedEdge {
                    src_symbol_index: Some(0),
                    dst_name: b_name,
                    kind: EdgeKind::Calls,
                    line: 2,
                    receiver: None,
                });
            } else {
                let prev_a = a_idx - 2;
                let prev_b = a_idx - 1;
                for prev in [prev_a, prev_b] {
                    edges.push(ExtractedEdge {
                        src_symbol_index: Some(prev),
                        dst_name: a_name.clone(),
                        kind: EdgeKind::Calls,
                        line: level * 4 + 1,
                        receiver: None,
                    });
                    edges.push(ExtractedEdge {
                        src_symbol_index: Some(prev),
                        dst_name: b_name.clone(),
                        kind: EdgeKind::Calls,
                        line: level * 4 + 1,
                        receiver: None,
                    });
                }
            }
            let _ = b_idx;
        }
        let end_idx = syms.len();
        syms.push(make_fn_sym("end", "end", 200));
        edges.push(ExtractedEdge {
            src_symbol_index: Some(end_idx - 2),
            dst_name: "end".to_string(),
            kind: EdgeKind::Calls,
            line: 190,
            receiver: None,
        });
        edges.push(ExtractedEdge {
            src_symbol_index: Some(end_idx - 1),
            dst_name: "end".to_string(),
            kind: EdgeKind::Calls,
            line: 191,
            receiver: None,
        });

        db.apply_scan_batch(
            &[PendingFileUpdate {
                path: "src/diamond.rs".to_string(),
                lang: Language::Rust,
                mtime_ns: 1,
                size_bytes: 100,
                line_count: 210,
                extracted: ExtractedFile {
                    symbols: syms,
                    edges,
                    ..Default::default()
                },
            }],
            &[],
            "/tmp",
            1,
        )
        .unwrap();

        let files = db.get_all_files().unwrap();
        let all_syms = db.all_symbols().unwrap();
        let all_edges = db.all_edges_compact().unwrap();
        let start_id = all_syms.iter().find(|s| s.name == "start").unwrap().id;
        let end_id = all_syms.iter().find(|s| s.name == "end").unwrap().id;

        let mut graph = GraphData::new(all_syms, files);
        graph.build_pass1(&all_edges, false);
        let s = graph.real_id(RealNode::Sym(start_id)).unwrap();
        let g = graph.real_id(RealNode::Sym(end_id)).unwrap();

        let t0 = Instant::now();
        let mut work = MAX_TOTAL_BFS_WORK;
        let (paths, _exhausted) = graph.find_k_paths(&[s], &[g], 32, 3, &mut work);
        let elapsed = t0.elapsed();

        assert_eq!(paths.len(), 3, "expected 3 distinct diamond paths");
        assert_ne!(paths[0].nodes, paths[1].nodes);
        assert_ne!(paths[1].nodes, paths[2].nodes);
        assert_ne!(paths[0].nodes, paths[2].nodes);
        assert!(
            elapsed < Duration::from_millis(500),
            "30-level diamond took too long: {elapsed:?}"
        );
    }

    #[test]
    fn adversarial_5000_homonym_hub_fast() {
        let mut db = Database::open_in_memory().unwrap();
        let mut updates = Vec::new();

        // Caller invokes ambiguous `dup`.
        updates.push(PendingFileUpdate {
            path: "src/caller.rs".to_string(),
            lang: Language::Rust,
            mtime_ns: 1,
            size_bytes: 50,
            line_count: 10,
            extracted: ExtractedFile {
                symbols: vec![make_fn_sym("caller", "caller", 1)],
                edges: vec![ExtractedEdge {
                    src_symbol_index: Some(0),
                    dst_name: "dup".to_string(),
                    kind: EdgeKind::Calls,
                    line: 2,
                    receiver: None,
                }],
                ..Default::default()
            },
        });

        // 5,000 homonym `dup` functions; only #42 calls `needle`.
        let mut syms = Vec::with_capacity(5001);
        let mut edges = Vec::new();
        for i in 0..5000u32 {
            syms.push(make_fn_sym("dup", &format!("m{i}::dup"), i + 1));
            if i == 42 {
                edges.push(ExtractedEdge {
                    src_symbol_index: Some(i as usize),
                    dst_name: "needle".to_string(),
                    kind: EdgeKind::Calls,
                    line: i + 1,
                    receiver: None,
                });
            }
        }
        syms.push(make_fn_sym("needle", "needle", 6000));
        updates.push(PendingFileUpdate {
            path: "src/dups.rs".to_string(),
            lang: Language::Rust,
            mtime_ns: 1,
            size_bytes: 50_000,
            line_count: 6001,
            extracted: ExtractedFile {
                symbols: syms,
                edges,
                ..Default::default()
            },
        });

        db.apply_scan_batch(&updates, &[], "/tmp", 1).unwrap();

        let t0 = Instant::now();
        let out = cmd_trace(
            &db,
            Path::new("/tmp"),
            "caller",
            "needle",
            TraceOptions::default(),
        )
        .unwrap();
        let elapsed = t0.elapsed();

        assert!(out.contains("found 1 path(s)"), "homonym hub:\n{out}");
        assert!(out.contains("m42::dup"), "expected m42::dup:\n{out}");
        assert!(
            elapsed < Duration::from_millis(1000),
            "5000-homonym hub took too long: {elapsed:?}"
        );
    }

    #[test]
    fn security_sanitization_broken_files_and_output_cap() {
        let repo = TempRepo::new("security");
        let evil_name = "src/bad\x1b[31m\u{202e}.rs";
        repo.write(
            "src/main.rs",
            "fn main() {\n    target(); // \x1b[31m\u{202e}spoof\n}\nfn target() {}\n",
        );

        let db = repo.index();
        let out = cmd_trace(
            &db,
            &repo.root,
            "main",
            "target",
            TraceOptions {
                snippets: true,
                ..Default::default()
            },
        )
        .unwrap();
        assert!(!out.contains('\x1b'), "raw ESC leaked:\n{out}");
        assert!(!out.contains('\u{202e}'), "raw bidi leaked:\n{out}");
        assert!(out.contains("\\x1b"), "ESC should be escaped:\n{out}");
        assert!(out.contains("\\u{202e}"), "bidi should be escaped:\n{out}");

        // Direct test of snippet sanitization & missing/escaping paths.
        let mut fake_files = HashMap::new();
        fake_files.insert(
            1,
            FileMeta {
                id: 1,
                path: evil_name.to_string(),
                language: "rust".to_string(),
                mtime_ns: 0,
                size_bytes: 0,
                line_count: 1,
            },
        );
        fake_files.insert(
            2,
            FileMeta {
                id: 2,
                path: "../outside.rs".to_string(),
                language: "rust".to_string(),
                mtime_ns: 0,
                size_bytes: 0,
                line_count: 1,
            },
        );
        let mut cache = SnippetCache::new();
        assert!(cache.get_line(&repo.root, &fake_files, 1, 1).is_none());
        assert!(cache.get_line(&repo.root, &fake_files, 2, 1).is_none());

        #[cfg(unix)]
        {
            let link_path = repo.root.join("src/escape.rs");
            let _ = std::os::unix::fs::symlink("/etc/passwd", &link_path);
            fake_files.insert(
                3,
                FileMeta {
                    id: 3,
                    path: "src/escape.rs".to_string(),
                    language: "rust".to_string(),
                    mtime_ns: 0,
                    size_bytes: 0,
                    line_count: 1,
                },
            );
            assert!(cache.get_line(&repo.root, &fake_files, 3, 1).is_none());
        }

        // Verify 64 KiB output cap holds.
        let mut big = String::new();
        let mut truncated = false;
        let line = "x".repeat(500);
        for _ in 0..300 {
            if !push_line(&mut big, &line, &mut truncated) {
                break;
            }
        }
        assert!(truncated, "expected truncation flag");
        big.push_str(TRUNCATION_NOTICE);
        assert!(big.len() <= TRACE_MAX_TOTAL_BYTES);
    }

    #[test]
    fn ambiguous_inline_mod_dst_symbol_id_is_preserved_in_pass2() {
        let repo = TempRepo::new("ambig_inline_mod");
        repo.write(
            "src/lib.rs",
            r#"
mod h1 {
    pub fn start() { super::h2::mid(); super::h1::end(); }
    pub fn mid() { super::h2::end(); }
    pub fn end() {}
}
mod h2 {
    pub fn start() { super::h1::mid(); }
    pub fn mid() { super::h1::start(); super::h2::end(); }
    pub fn end() { super::h1::end(); }
}
"#,
        );

        let db = repo.index();
        let out = cmd_trace(
            &db,
            &repo.root,
            "start",
            "end",
            TraceOptions {
                max_depth: 8,
                max_paths: 5,
                snippets: false,
                exact_only: false,
            },
        )
        .unwrap();
        assert!(
            out.contains("Path 1 (1 hop"),
            "expected direct ambiguous path via dst_symbol_id:\n{out}"
        );
    }

    #[test]
    fn pass2_many_distinct_scoped_homonym_edges_stays_fast() {
        let repo = TempRepo::new("pass2_suffix_bomb");
        let mut src = String::from("fn caller() {\n");
        for i in 0..1000 {
            src.push_str(&format!("    pkg{i}::dup();\n"));
        }
        src.push_str("}\nfn needle() {}\n");
        for i in 0..3000 {
            src.push_str(&format!("mod m{i} {{ pub fn dup() {{}} }}\n"));
        }
        repo.write("src/lib.rs", &src);

        let db = repo.index();
        let t0 = std::time::Instant::now();
        let out = cmd_trace(&db, &repo.root, "caller", "needle", TraceOptions::default()).unwrap();
        let elapsed = t0.elapsed();
        assert!(out.contains("No path found"), "{out}");
        assert!(
            elapsed.as_secs_f64() < 1.0,
            "pass2 suffix scan took too long: {elapsed:?}"
        );
    }

    #[test]
    fn many_calls_to_class_with_constructors_stays_fast() {
        let repo = TempRepo::new("ctor_storm");
        let mut py = String::new();
        for i in 0..50 {
            py.push_str(&format!(
                "class C:\n    def __init__(self):\n        self.x = {i}\n"
            ));
        }
        py.push_str("def caller():\n");
        for _ in 0..2000 {
            py.push_str("    C()\n");
        }
        py.push_str("def target():\n    pass\n");
        repo.write("src/bulk.py", &py);

        let db = repo.index();
        let t0 = Instant::now();
        let out = cmd_trace(&db, &repo.root, "caller", "target", TraceOptions::default()).unwrap();
        let elapsed = t0.elapsed();
        assert!(out.contains("No path found"), "{out}");
        assert!(
            elapsed < Duration::from_millis(500),
            "ctor storm took too long: {elapsed:?}"
        );
    }

    #[test]
    fn many_distinct_ambiguous_type_method_names_never_drop_valid_path() {
        let repo = TempRepo::new("pass2_no_drop");
        let mut edges = Vec::new();
        let mut syms = vec![make_fn_sym("caller", "caller", 1), make_fn_sym("goal", "goal", 2)];
        // 1,500 distinct ambiguous Type{i}::act() edges; the last one reaches goal.
        for i in 0..1500 {
            let name = format!("Type{i}::act");
            edges.push(ExtractedEdge {
                src_symbol_index: Some(0),
                dst_name: name,
                kind: EdgeKind::Calls,
                line: 10 + i as u32,
                receiver: None,
            });
        }
        syms.push(ExtractedSymbol {
            parent_index: None,
            kind: SymbolKind::Method,
            name: "act".to_string(),
            qualified_name: "ns::Type1499::act".to_string(),
            signature: "fn act()".to_string(),
            doc: String::new(),
            start_line: 3,
            end_line: 4,
            is_declaration: false,
        });
        syms.push(ExtractedSymbol {
            parent_index: None,
            kind: SymbolKind::Method,
            name: "act".to_string(),
            qualified_name: "other::Type1499::act".to_string(),
            signature: "fn act()".to_string(),
            doc: String::new(),
            start_line: 5,
            end_line: 6,
            is_declaration: false,
        });
        edges.push(ExtractedEdge {
            src_symbol_index: Some(2),
            dst_name: "goal".to_string(),
            kind: EdgeKind::Calls,
            line: 4,
            receiver: None,
        });

        let mut db = Database::open_in_memory().unwrap();
        db.apply_scan_batch(
            &[PendingFileUpdate {
                path: "src/lib.rs".to_string(),
                lang: Language::Rust,
                mtime_ns: 1,
                size_bytes: 100,
                line_count: 100,
                extracted: ExtractedFile {
                    symbols: syms,
                    edges,
                    ..Default::default()
                },
            }],
            &[],
            "/repo",
            1,
        )
        .unwrap();

        let t0 = Instant::now();
        let out = cmd_trace(&db, &repo.root, "caller", "goal", TraceOptions::default()).unwrap();
        let elapsed = t0.elapsed();
        assert!(out.contains("found 1 path(s)"), "must not drop 1499th call:\n{out}");
        assert!(out.contains("ns::Type1499::act"), "{out}");
        assert!(
            elapsed < Duration::from_millis(500),
            "indexed suffix lookup took too long: {elapsed:?}"
        );
    }

    #[test]
    fn struct_and_class_endpoints_expand_member_methods() {
        let repo = TempRepo::new("container_ep");
        repo.write(
            "src/lib.rs",
            r#"
pub struct Database;
impl Database {
    pub fn open(&self) {
        helper();
    }
}
fn helper() {}
pub fn entry(db: &Database) {
    db.open();
}
"#,
        );
        repo.write(
            "src/store.py",
            r#"
class Store:
    def load(self):
        py_helper()
def py_helper():
    pass
def py_entry(s):
    s.load()
"#,
        );

        let db = repo.index();
        let rs_out = cmd_trace(&db, &repo.root, "Database", "helper", TraceOptions::default()).unwrap();
        assert!(rs_out.contains("Path 1 (1 hop"), "struct -> helper:\n{rs_out}");
        assert!(rs_out.contains("Database::open"), "{rs_out}");

        let rs_in = cmd_trace(&db, &repo.root, "entry", "Database", TraceOptions::default()).unwrap();
        assert!(rs_in.contains("Path 1 (1 hop"), "entry -> struct:\n{rs_in}");

        let py_out = cmd_trace(&db, &repo.root, "Store", "py_helper", TraceOptions::default()).unwrap();
        assert!(py_out.contains("Path 1 (1 hop"), "class -> helper:\n{py_out}");
        assert!(py_out.contains("Store::load"), "{py_out}");
    }

    #[test]
    fn homonym_classes_across_files_do_not_mix_methods_and_rust_mod_expands() {
        let repo = TempRepo::new("homonym_types");
        repo.write(
            "src/a.py",
            "class Config:\n    def safe_a(self):\n        pass\n",
        );
        repo.write(
            "src/b.py",
            "class Config:\n    def run_b(self):\n        secret_b()\ndef secret_b():\n    pass\n",
        );
        repo.write(
            "src/a.js",
            "export class Config { safeA() {} }\n",
        );
        repo.write(
            "src/b.js",
            "export class Config { runB() { secretB(); } }\nexport function secretB() {}\n",
        );
        repo.write(
            "src/a.rs",
            "pub struct Config;\nimpl Config { pub fn safe_a(&self) {} }\n",
        );
        repo.write(
            "src/b.rs",
            "pub struct Config;\nimpl Config { pub fn run_b(&self) { secret_rs(); } }\nfn secret_rs() {}\n",
        );
        repo.write("src/lib.rs", "pub mod sub;\n");
        repo.write("src/sub.rs", "pub fn go() { leaf(); }\nfn leaf() {}\n");

        let db = repo.index();
        let py = cmd_trace(&db, &repo.root, "a.py:Config", "secret_b", TraceOptions::default()).unwrap();
        assert!(py.contains("No path found"), "a.py:Config must not reach secret_b:\n{py}");

        let js = cmd_trace(&db, &repo.root, "a.js:Config", "secretB", TraceOptions::default()).unwrap();
        assert!(js.contains("No path found"), "a.js:Config must not reach secretB:\n{js}");

        let rs = cmd_trace(&db, &repo.root, "a.rs:Config", "secret_rs", TraceOptions::default()).unwrap();
        assert!(rs.contains("No path found"), "a.rs:Config must not reach secret_rs:\n{rs}");

        let mod_out = cmd_trace(&db, &repo.root, "sub", "leaf", TraceOptions::default()).unwrap();
        assert!(mod_out.contains("Path 1 (1 hop"), "out-of-line mod sub -> leaf:\n{mod_out}");
    }

    #[test]
    fn homonym_types_in_one_cpp_file_keep_their_own_methods() {
        let repo = TempRepo::new("cpp_same_file_types");
        repo.write(
            "w.cpp",
            "void leaf() {}\n\
             namespace a { class W { public: void x(); }; }\n\
             namespace b { class W { public: void go(); }; }\n\
             void a::W::x() {}\n\
             void b::W::go() { leaf(); }\n",
        );

        let db = repo.index();
        let b_out = cmd_trace(&db, &repo.root, "b::W", "leaf", TraceOptions::default()).unwrap();
        assert!(b_out.contains("b::W::go"), "b::W -> leaf:\n{b_out}");

        let a_out = cmd_trace(&db, &repo.root, "a::W", "leaf", TraceOptions::default()).unwrap();
        assert!(a_out.contains("No path found"), "a::W must not reach leaf:\n{a_out}");
    }

    #[test]
    fn rust_mod_endpoints_follow_crate_roots_and_skip_inline_modules() {
        let repo = TempRepo::new("mod_roots");
        repo.write("src/lib.rs", "pub mod db;\n");
        repo.write("src/db.rs", "pub fn open() { go(); }\nfn go() {}\n");
        repo.write("src/main.rs", "mod db {\n    pub fn inline_only() {}\n}\nfn main() {}\n");
        repo.write("tests/it.rs", "mod common;\n");
        repo.write("tests/common/mod.rs", "pub fn setup() { test_leaf(); }\nfn test_leaf() {}\n");
        repo.write("src/bin/tool.rs", "mod util;\nfn main() {}\n");
        repo.write("src/bin/util.rs", "pub fn run() { bin_leaf(); }\nfn bin_leaf() {}\n");

        let db = repo.index();
        let trace = |from: &str, to: &str| {
            cmd_trace(&db, &repo.root, from, to, TraceOptions::default()).unwrap()
        };
        // Files in `tests/` and `src/bin/` are crate roots: their modules sit next to them.
        let common = trace("common", "test_leaf");
        assert!(common.contains("Path 1 (1 hop"), "tests/it.rs mod common:\n{common}");
        let util = trace("util", "bin_leaf");
        assert!(util.contains("Path 1 (1 hop"), "src/bin/tool.rs mod util:\n{util}");

        let lib_db = trace("src/lib.rs:db", "go");
        assert!(lib_db.contains("Path 1 (1 hop"), "src/lib.rs mod db:\n{lib_db}");
        let inline_db = trace("src/main.rs:db", "go");
        assert!(inline_db.contains("No path found"), "inline mod db:\n{inline_db}");
    }

    #[test]
    fn cross_language_zig_embed_glsl_chain_and_no_false_helper_fanout() {
        let repo = TempRepo::new("zig_glsl_trace");
        repo.write(
            "src/main.zig",
            "const FRAG = @embedFile(\"../shaders/voxel.frag\");\n\
             pub fn main() void {\n\
                 const s = @embedFile(\"../shaders/voxel.frag\");\n\
                 _ = s;\n\
                 _ = FRAG;\n\
             }\n",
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
        repo.write(
            "shaders/noise.glsl",
            "#version 450\n\
             float fbm3d(vec3 p) { return p.x; }\n\
             float unused_noise(vec3 p) { return p.y; }\n",
        );

        let db = repo.index();
        let ok = cmd_trace(
            &db,
            &repo.root,
            "main.zig:main",
            "noise.glsl:fbm3d",
            TraceOptions::default(),
        )
        .unwrap();
        assert!(
            ok.contains("shaders/voxel.frag")
                && ok.contains("voxel.frag")
                && ok.contains("fbm3d")
                && ok.contains("Path 1"),
            "expected zig -> voxel.frag -> main -> fbm3d:\n{ok}"
        );

        let ok_file = cmd_trace(
            &db,
            &repo.root,
            "src/main.zig",
            "noise.glsl:fbm3d",
            TraceOptions::default(),
        )
        .unwrap();
        assert!(
            ok_file.contains("Path 1") && ok_file.contains("shaders/voxel.frag"),
            "expected file-level @embedFile trace:\n{ok_file}"
        );

        let none = cmd_trace(
            &db,
            &repo.root,
            "main.zig:main",
            "noise.glsl:unused_noise",
            TraceOptions::default(),
        )
        .unwrap();
        assert!(
            none.contains("No path found"),
            "must not invent false path to uncalled GLSL helper:\n{none}"
        );
    }
}
