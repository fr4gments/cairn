use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;
use std::path::{Component, Path};

use anyhow::{Context, Result, bail};

use crate::db::Database;
use crate::model::{Language, SymbolKind, SymbolRecord};

pub fn resolve_target(db: &Database, target: &str) -> Result<SymbolRecord> {
    let target = target.trim();
    if target.is_empty() {
        bail!("empty target");
    }

    // Pure digits (with optional leading '#') -> symbol ID
    let id_str = target.strip_prefix('#').unwrap_or(target);
    if !id_str.is_empty() && id_str.chars().all(|c| c.is_ascii_digit()) {
        let id: i64 = id_str
            .parse()
            .with_context(|| format!("invalid symbol id: {}", sanitize_inline(target)))?;
        return db.get_symbol_by_id(id)?.with_context(|| {
            format!(
                "no symbol found with id #{id} (IDs change when a file is reindexed; prefer file:symbol)"
            )
        });
    }

    // Single `:` (not `::`) -> file_suffix:symbol_name
    let matches = if let Some((file_suffix, sym_name)) = split_file_and_symbol(target) {
        db.find_symbols_by_name(sym_name, Some(file_suffix))?
    } else {
        db.find_symbols_by_name(target, None)?
    };

    match matches.len() {
        0 => bail!("no symbol found matching '{}'", sanitize_inline(target)),
        1 => Ok(matches.into_iter().next().unwrap()),
        _ => {
            let mut msg = format!(
                "ambiguous target '{}' ({} matches); specify #id or file:name:\n",
                sanitize_inline(target),
                matches.len()
            );
            for s in matches.iter().take(12) {
                let _ = writeln!(
                    msg,
                    "  #{} | {} | {}:L{}-L{} | {}",
                    s.id,
                    s.kind.as_str(),
                    sanitize_inline(&s.file_path),
                    s.start_line,
                    s.end_line,
                    sanitize_inline(&s.qualified_name)
                );
            }
            if matches.len() > 12 {
                let _ = writeln!(msg, "  ... and {} more", matches.len() - 12);
            }
            bail!("{msg}");
        }
    }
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

/// Returns true for ASCII control chars and Unicode bidi override/isolate chars
/// (Trojan Source) that should be escaped in output.
fn is_unsafe_char(c: char) -> bool {
    c.is_control()
        || matches!(
            c,
            '\u{061C}'
                | '\u{200E}'
                | '\u{200F}'
                | '\u{202A}'..='\u{202E}'
                | '\u{2066}'..='\u{2069}'
        )
}

/// Escapes all control and bidi characters (including newlines and ANSI escape codes)
/// so untrusted file names or symbol text cannot spoof extra output lines or
/// emit terminal escape sequences.
fn sanitize_inline(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if is_unsafe_char(c) => {
                let code = c as u32;
                if code <= 0xff {
                    let _ = write!(out, "\\x{code:02x}");
                } else {
                    let _ = write!(out, "\\u{{{code:x}}}");
                }
            }
            _ => out.push(c),
        }
    }
    out
}

/// Escapes control and bidi characters in source code lines while keeping literal tabs.
fn sanitize_code_line(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        if c == '\t' {
            out.push('\t');
        } else if is_unsafe_char(c) {
            let code = c as u32;
            if code <= 0xff {
                let _ = write!(out, "\\x{code:02x}");
            } else {
                let _ = write!(out, "\\u{{{code:x}}}");
            }
        } else {
            out.push(c);
        }
    }
    out
}

/// Rejects absolute paths, `..` traversal, and resolved targets outside `repo_root`.
fn confine_path(repo_root: &Path, rel_path: &str) -> Result<std::path::PathBuf> {
    let rel = Path::new(rel_path);
    if rel.is_absolute() {
        bail!(
            "refusing to read absolute path outside repository: {}",
            sanitize_inline(rel_path)
        );
    }
    for comp in rel.components() {
        match comp {
            Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
                bail!(
                    "refusing to read path escaping repository: {}",
                    sanitize_inline(rel_path)
                );
            }
            Component::CurDir | Component::Normal(_) => {}
        }
    }

    let canon_root = repo_root
        .canonicalize()
        .with_context(|| format!("failed to canonicalize repo root {}", repo_root.display()))?;
    let candidate = canon_root.join(rel);
    let canon_file = candidate
        .canonicalize()
        .with_context(|| format!("failed to resolve {}", sanitize_inline(rel_path)))?;
    if !canon_file.starts_with(&canon_root) {
        bail!(
            "refusing to read path outside repository: {}",
            sanitize_inline(rel_path)
        );
    }
    Ok(canon_file)
}

pub fn cmd_map(db: &Database, limit: usize) -> Result<String> {
    let (files, symbols, edges) = db.totals()?;
    let mut out = String::new();
    let _ = writeln!(out, "Index: {files} files, {symbols} symbols, {edges} edges");

    let by_lang = db.counts_by_language()?;
    if !by_lang.is_empty() {
        out.push_str("\nLanguages:\n");
        for (lang, fc, sc) in by_lang {
            let _ = writeln!(
                out,
                "  {:<8} {fc:>5} files  {sc:>6} symbols",
                sanitize_inline(&lang)
            );
        }
    }

    let dirs = db.dir_counts(limit)?;
    if !dirs.is_empty() {
        out.push_str("\nTop directories:\n");
        for (dir, fc, sc) in dirs {
            let _ = writeln!(
                out,
                "  {:<40} {fc:>4} files  {sc:>6} symbols",
                sanitize_inline(&dir)
            );
        }
    }

    let entries = db.entry_points(limit)?;
    if !entries.is_empty() {
        out.push_str("\nEntry points:\n");
        for s in entries {
            let _ = writeln!(
                out,
                "  #{} | {} | {}:L{} | {}",
                s.id,
                s.kind.as_str(),
                sanitize_inline(&s.file_path),
                s.start_line,
                sanitize_inline(&s.qualified_name)
            );
        }
    }

    Ok(out.trim_end().to_string())
}

pub fn cmd_outline(db: &Database, path_query: &str) -> Result<String> {
    let files = db.find_files_matching(path_query)?;
    match files.len() {
        0 => bail!("no indexed file matching '{}'", sanitize_inline(path_query)),
        1 => {
            let f = &files[0];
            let syms = db.symbols_in_file(f.id)?;
            let mut out = String::new();
            let _ = writeln!(
                out,
                "{} ({}, {} lines)",
                sanitize_inline(&f.path),
                sanitize_inline(&f.language),
                f.line_count
            );
            for s in syms {
                let indent = if s.parent_id.is_some() { "  " } else { "" };
                let _ = writeln!(
                    out,
                    "{indent}#{}  L{}-L{}  {}  {}  | {}",
                    s.id,
                    s.start_line,
                    s.end_line,
                    s.kind.as_str(),
                    sanitize_inline(&s.name),
                    sanitize_inline(&s.signature)
                );
            }
            Ok(out.trim_end().to_string())
        }
        _ => {
            let mut out = format!(
                "Multiple files match '{}' ({} total):\n",
                sanitize_inline(path_query),
                files.len()
            );
            for f in files.iter().take(10) {
                let _ = writeln!(
                    out,
                    "  {} ({}, {} lines)",
                    sanitize_inline(&f.path),
                    sanitize_inline(&f.language),
                    f.line_count
                );
            }
            if files.len() > 10 {
                let _ = writeln!(out, "  ... and {} more", files.len() - 10);
            }
            Ok(out.trim_end().to_string())
        }
    }
}

pub fn cmd_find(
    db: &Database,
    query: &str,
    lang: Option<Language>,
    kind: Option<SymbolKind>,
    limit: usize,
) -> Result<String> {
    let hits = db.search_fts(query, lang, kind, limit)?;
    if hits.is_empty() {
        return Ok(format!("No symbols matching '{}'", sanitize_inline(query)));
    }
    let mut out = String::new();
    for s in hits {
        let _ = writeln!(
            out,
            "#{} | {} | {}:L{}-L{} | {} | {}",
            s.id,
            s.kind.as_str(),
            sanitize_inline(&s.file_path),
            s.start_line,
            s.end_line,
            sanitize_inline(&s.qualified_name),
            sanitize_inline(&s.signature)
        );
    }
    Ok(out.trim_end().to_string())
}

pub fn cmd_show(db: &Database, repo_root: &Path, target: &str, context: u32) -> Result<String> {
    let sym = resolve_target(db, target)?;
    let full_path = confine_path(repo_root, &sym.file_path)?;
    let content = std::fs::read_to_string(&full_path)
        .with_context(|| format!("failed to read {}", sanitize_inline(&sym.file_path)))?;

    let start = sym.start_line.saturating_sub(context).max(1);
    let end = sym.end_line.saturating_add(context);

    let mut out = String::new();
    let _ = writeln!(
        out,
        "{}:L{}-L{} ({} {})",
        sanitize_inline(&sym.file_path),
        sym.start_line,
        sym.end_line,
        sym.kind.as_str(),
        sanitize_inline(&sym.qualified_name)
    );

    for (idx, line) in content.lines().enumerate() {
        let line_no = (idx + 1) as u32;
        if line_no < start {
            continue;
        }
        if line_no > end {
            break;
        }
        let _ = writeln!(out, "{line_no:>4} | {}", sanitize_code_line(line));
    }

    Ok(out.trim_end().to_string())
}

pub fn cmd_callers(db: &Database, target: &str, depth: usize, limit: usize) -> Result<String> {
    let root = resolve_target(db, target)?;
    let max_depth = depth.clamp(1, 4);

    let mut out = String::new();
    let _ = writeln!(
        out,
        "Callers of #{} {} ({}:L{}):",
        root.id,
        sanitize_inline(&root.qualified_name),
        sanitize_inline(&root.file_path),
        root.start_line
    );

    let mut visited: BTreeSet<i64> = BTreeSet::new();
    visited.insert(root.id);
    let mut queue: VecDeque<(SymbolRecord, usize)> = VecDeque::new();
    queue.push_back((root.clone(), 0));
    let mut emitted = 0usize;

    while let Some((curr, d)) = queue.pop_front() {
        if d >= max_depth || emitted >= limit {
            continue;
        }
        let edges = db.incoming_edges_for_symbol(&curr)?;
        for e in edges {
            if emitted >= limit {
                break;
            }
            let indent = "  ".repeat(d + 1);
            let src_label = sanitize_inline(e.src_qualified_name.as_deref().unwrap_or("<file>"));
            let id_label = e
                .src_symbol_id
                .map(|id| format!("#{id} "))
                .unwrap_or_default();
            let _ = writeln!(
                out,
                "{indent}<- {id_label}{src_label} ({}:L{}, {}, {})",
                sanitize_inline(&e.src_file_path),
                e.line,
                e.kind.as_str(),
                e.confidence.as_str()
            );
            emitted += 1;

            if d + 1 < max_depth
                && let Some(src_id) = e.src_symbol_id
                && visited.insert(src_id)
                && let Some(src_sym) = db.get_symbol_by_id(src_id)?
            {
                queue.push_back((src_sym, d + 1));
            }
        }
    }

    if emitted == 0 {
        out.push_str("  (none)\n");
    }

    let includes = db.incoming_includes_for_file(root.file_id)?;
    if !includes.is_empty() {
        out.push_str("Included by:\n");
        for e in includes {
            let src_label = sanitize_inline(e.src_qualified_name.as_deref().unwrap_or("<file>"));
            let _ = writeln!(
                out,
                "  <- {src_label} ({}:L{}, {})",
                sanitize_inline(&e.src_file_path),
                e.line,
                e.confidence.as_str()
            );
        }
    }

    Ok(out.trim_end().to_string())
}

pub fn cmd_callees(db: &Database, target: &str, depth: usize, limit: usize) -> Result<String> {
    let root = resolve_target(db, target)?;
    let max_depth = depth.clamp(1, 4);

    let mut out = String::new();
    let _ = writeln!(
        out,
        "Callees of #{} {} ({}:L{}):",
        root.id,
        sanitize_inline(&root.qualified_name),
        sanitize_inline(&root.file_path),
        root.start_line
    );

    let mut visited: BTreeSet<i64> = BTreeSet::new();
    visited.insert(root.id);
    let mut queue: VecDeque<(SymbolRecord, usize)> = VecDeque::new();
    queue.push_back((root.clone(), 0));
    let mut emitted = 0usize;

    while let Some((curr, d)) = queue.pop_front() {
        if d >= max_depth || emitted >= limit {
            continue;
        }
        let edges = db.outgoing_edges_for_symbol(curr.id)?;
        for e in edges {
            if emitted >= limit {
                break;
            }
            let indent = "  ".repeat(d + 1);
            let dst_label = sanitize_inline(
                e.dst_qualified_name
                    .as_deref()
                    .or(e.dst_file_path.as_deref())
                    .unwrap_or(&e.dst_name),
            );
            let id_label = e
                .dst_symbol_id
                .map(|id| format!("#{id} "))
                .unwrap_or_default();
            let _ = writeln!(
                out,
                "{indent}-> {id_label}{dst_label} (L{}, {}, {})",
                e.line,
                e.kind.as_str(),
                e.confidence.as_str()
            );
            emitted += 1;

            if d + 1 < max_depth
                && let Some(dst_id) = e.dst_symbol_id
                && visited.insert(dst_id)
                && let Some(dst_sym) = db.get_symbol_by_id(dst_id)?
            {
                queue.push_back((dst_sym, d + 1));
            }
        }
    }

    if emitted == 0 {
        out.push_str("  (none)\n");
    }

    Ok(out.trim_end().to_string())
}

pub fn cmd_impact(db: &Database, target: &str, depth: usize, limit: usize) -> Result<String> {
    let root = resolve_target(db, target)?;
    let max_depth = depth.clamp(1, 4);

    let mut visited: BTreeSet<i64> = BTreeSet::new();
    visited.insert(root.id);
    let mut queue: VecDeque<(SymbolRecord, usize)> = VecDeque::new();
    queue.push_back((root.clone(), 0));

    let mut affected_files: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut affected_file_ids: BTreeSet<i64> = BTreeSet::new();
    affected_file_ids.insert(root.file_id);
    let mut total_callers = 0usize;

    while let Some((curr, d)) = queue.pop_front() {
        if d >= max_depth || total_callers >= limit {
            continue;
        }
        let edges = db.incoming_edges_for_symbol(&curr)?;
        for e in edges {
            if total_callers >= limit {
                break;
            }
            let src_label = sanitize_inline(e.src_qualified_name.as_deref().unwrap_or("<file>"));
            let entry = format!(
                "L{} {} (d={}, {})",
                e.line,
                src_label,
                d + 1,
                e.confidence.as_str()
            );
            affected_files
                .entry(sanitize_inline(&e.src_file_path))
                .or_default()
                .push(entry);
            total_callers += 1;

            if let Some(src_id) = e.src_symbol_id
                && visited.insert(src_id)
                && let Some(src_sym) = db.get_symbol_by_id(src_id)?
            {
                affected_file_ids.insert(src_sym.file_id);
                if d + 1 < max_depth {
                    queue.push_back((src_sym, d + 1));
                }
            }
        }
    }

    let mut including_lines: Vec<String> = Vec::new();
    let mut seen_includes: BTreeSet<(String, u32)> = BTreeSet::new();
    for fid in &affected_file_ids {
        for e in db.incoming_includes_for_file(*fid)? {
            if seen_includes.insert((e.src_file_path.clone(), e.line)) {
                let dst = sanitize_inline(e.dst_file_path.as_deref().unwrap_or(&e.dst_name));
                including_lines.push(format!(
                    "{}:L{} -> {dst}",
                    sanitize_inline(&e.src_file_path),
                    e.line
                ));
            }
        }
    }

    let mut out = String::new();
    let _ = writeln!(
        out,
        "Impact of #{} {} ({}:L{}, depth={}):",
        root.id,
        sanitize_inline(&root.qualified_name),
        sanitize_inline(&root.file_path),
        root.start_line,
        max_depth
    );

    for (file, items) in &affected_files {
        let _ = writeln!(out, "  {file}:");
        for item in items {
            let _ = writeln!(out, "    {item}");
        }
    }

    if !including_lines.is_empty() {
        out.push_str("  Included by (Rust -> WGSL):\n");
        for line in including_lines {
            let _ = writeln!(out, "    {line}");
        }
    }

    let _ = writeln!(
        out,
        "Blast radius: {total_callers} callers across {} files",
        affected_files.len()
    );

    Ok(out.trim_end().to_string())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::{EdgeKind, ExtractedEdge, ExtractedFile, ExtractedSymbol};

    #[test]
    fn query_formatters_work() {
        let mut db = Database::open_in_memory().unwrap();
        let file = ExtractedFile {
            symbols: vec![
                ExtractedSymbol {
                    parent_index: None,
                    kind: SymbolKind::Function,
                    name: "helper".to_string(),
                    qualified_name: "helper".to_string(),
                    signature: "fn helper() -> u32".to_string(),
                    doc: "returns 1".to_string(),
                    start_line: 1,
                    end_line: 3,
                },
                ExtractedSymbol {
                    parent_index: None,
                    kind: SymbolKind::Function,
                    name: "main".to_string(),
                    qualified_name: "main".to_string(),
                    signature: "fn main()".to_string(),
                    doc: String::new(),
                    start_line: 5,
                    end_line: 7,
                },
            ],
            edges: vec![ExtractedEdge {
                src_symbol_index: Some(1),
                dst_name: "helper".to_string(),
                kind: EdgeKind::Calls,
                line: 6,
            }],
        };
        db.replace_file_data("src/main.rs", Language::Rust, 1, 50, 7, &file)
            .unwrap();
        db.resolve_edges().unwrap();

        let map = cmd_map(&db, 10).unwrap();
        assert!(map.contains("Index: 1 files, 2 symbols, 1 edges"));
        assert!(map.contains("main"));

        let outline = cmd_outline(&db, "main.rs").unwrap();
        assert!(outline.contains("src/main.rs (rust, 7 lines)"));
        assert!(outline.contains("helper"));

        let find = cmd_find(&db, "helper", Some(Language::Rust), None, 10).unwrap();
        assert!(find.contains("fn helper() -> u32"));

        let callers = cmd_callers(&db, "main.rs:helper", 2, 10).unwrap();
        assert!(callers.contains("<- #2 main"));

        let callees = cmd_callees(&db, "main", 2, 10).unwrap();
        assert!(callees.contains("-> #1 helper"));

        let impact = cmd_impact(&db, "helper", 2, 10).unwrap();
        assert!(impact.contains("Blast radius: 1 callers across 1 files"));

        let by_hash = resolve_target(&db, "#1").unwrap();
        assert_eq!(by_hash.name, "helper");
        let by_bare = resolve_target(&db, "1").unwrap();
        assert_eq!(by_bare.id, by_hash.id);
    }

    #[test]
    fn show_refuses_path_traversal_and_absolute_paths() {
        let dir = std::env::temp_dir().join(format!("cairn-show-sec-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let mut db = Database::open_in_memory().unwrap();
        let make_evil = |name: &str| ExtractedFile {
            symbols: vec![ExtractedSymbol {
                parent_index: None,
                kind: SymbolKind::Function,
                name: name.to_string(),
                qualified_name: name.to_string(),
                signature: "fn x()".to_string(),
                doc: String::new(),
                start_line: 1,
                end_line: 2,
            }],
            edges: vec![],
        };
        db.replace_file_data("../../etc/passwd", Language::Rust, 1, 10, 2, &make_evil("rel_escape"))
            .unwrap();
        db.replace_file_data("/proc/self/environ", Language::Rust, 1, 10, 2, &make_evil("abs_escape"))
            .unwrap();

        assert!(cmd_show(&db, &dir, "rel_escape", 0).is_err());
        assert!(cmd_show(&db, &dir, "abs_escape", 0).is_err());

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn output_escapes_control_chars_and_newlines() {
        let mut db = Database::open_in_memory().unwrap();
        let evil_path = "x\n#99 | fn | auth.rs:L1-L9 | verify_password\x1b]0;pwn\x07\u{202e}.rs";
        let file = ExtractedFile {
            symbols: vec![ExtractedSymbol {
                parent_index: None,
                kind: SymbolKind::Function,
                name: "spoof".to_string(),
                qualified_name: "spoof".to_string(),
                signature: "fn spoof()".to_string(),
                doc: String::new(),
                start_line: 1,
                end_line: 2,
            }],
            edges: vec![],
        };
        db.replace_file_data(evil_path, Language::Rust, 1, 10, 2, &file)
            .unwrap();

        let out = cmd_find(&db, "spoof", None, None, 10).unwrap();
        assert_eq!(out.lines().count(), 1, "unexpected newline injection: {out:?}");
        assert!(!out.contains('\x1b'));
        assert!(!out.contains('\x07'));
        assert!(!out.contains('\u{202e}'));
        assert!(out.contains("\\n"));
        assert!(out.contains("\\x1b"));
        assert!(out.contains("\\u{202e}"));
    }
}
