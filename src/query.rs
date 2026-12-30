use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::fmt::Write as _;
use std::path::{Component, Path};

use anyhow::{Context, Result, bail};

use crate::db::Database;
use crate::extract::extract_file_for_path;
use crate::git::DiffScope;
use crate::model::{ExtractedSymbol, HotspotSort, Language, SymbolKind, SymbolRecord};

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
            // If multiple matches exist but exactly one is a concrete definition
            // (e.g. `.hpp` prototype + `.cpp` definition), resolve directly to it.
            let defs: Vec<SymbolRecord> = matches
                .iter()
                .filter(|s| !s.is_declaration)
                .cloned()
                .collect();
            if defs.len() == 1 {
                return Ok(defs.into_iter().next().unwrap());
            }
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
                    sanitize_explore_label(&s.file_path),
                    s.start_line,
                    s.end_line,
                    sanitize_explore_label(&s.qualified_name)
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
pub(crate) fn is_unsafe_char(c: char) -> bool {
    c.is_control()
        || matches!(
            c,
            '\u{061C}'
                | '\u{200E}'
                | '\u{200F}'
                | '\u{2028}'
                | '\u{2029}'
                | '\u{202A}'..='\u{202E}'
                | '\u{2066}'..='\u{2069}'
        )
}

/// Escapes all control and bidi characters (including newlines and ANSI escape codes)
/// so untrusted file names or symbol text cannot spoof extra output lines or
/// emit terminal escape sequences.
pub(crate) fn sanitize_inline(s: &str) -> String {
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
pub(crate) fn sanitize_code_line(s: &str) -> String {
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

const EXPLORE_MAX_LINE_CHARS: usize = 300;
const EXPLORE_MAX_LABEL_CHARS: usize = 200;
const EXPLORE_MAX_TOTAL_BYTES: usize = 64 * 1024;

pub(crate) fn truncate_chars(s: &str, max_chars: usize) -> String {
    let mut chars = s.char_indices();
    if let Some((byte_idx, _)) = chars.nth(max_chars) {
        let remaining = chars.count() + 1;
        format!("{}... (+{remaining} chars)", &s[..byte_idx])
    } else {
        s.to_string()
    }
}

pub(crate) fn sanitize_explore_label(s: &str) -> String {
    truncate_chars(&sanitize_inline(s), EXPLORE_MAX_LABEL_CHARS)
}

#[cfg(unix)]
fn read_regular_file_bounded(path: &Path, max_bytes: u64) -> std::io::Result<String> {
    use std::io::{self, Read};
    use std::os::unix::fs::OpenOptionsExt;

    #[cfg(all(
        target_os = "linux",
        any(
            target_arch = "x86_64",
            target_arch = "x86",
            target_arch = "aarch64",
            target_arch = "arm",
            target_arch = "riscv64",
            target_arch = "powerpc64",
            target_arch = "s390x"
        )
    ))]
    const O_NONBLOCK: i32 = 0o4000;
    #[cfg(any(
        target_os = "macos",
        target_os = "freebsd",
        target_os = "openbsd",
        target_os = "netbsd",
        target_os = "dragonfly"
    ))]
    const O_NONBLOCK: i32 = 0x0004;
    #[cfg(not(any(
        all(
            target_os = "linux",
            any(
                target_arch = "x86_64",
                target_arch = "x86",
                target_arch = "aarch64",
                target_arch = "arm",
                target_arch = "riscv64",
                target_arch = "powerpc64",
                target_arch = "s390x"
            )
        ),
        any(
            target_os = "macos",
            target_os = "freebsd",
            target_os = "openbsd",
            target_os = "netbsd",
            target_os = "dragonfly"
        )
    )))]
    const O_NONBLOCK: i32 = 0;

    let pre_meta = std::fs::metadata(path)?;
    if !pre_meta.is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "not a regular file",
        ));
    }

    let mut opts = std::fs::OpenOptions::new();
    opts.read(true);
    if O_NONBLOCK != 0 {
        opts.custom_flags(O_NONBLOCK);
    }
    let file = opts.open(path)?;
    let meta = file.metadata()?;
    if !meta.is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "not a regular file",
        ));
    }
    if meta.len() > max_bytes {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("file exceeds maximum size ({} > {max_bytes} bytes)", meta.len()),
        ));
    }

    let mut buf = Vec::new();
    file.take(max_bytes.saturating_add(1))
        .read_to_end(&mut buf)?;
    if buf.len() as u64 > max_bytes {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("file exceeds maximum size ({max_bytes} bytes)"),
        ));
    }
    String::from_utf8(buf).map_err(|err| io::Error::new(io::ErrorKind::InvalidData, err))
}

#[cfg(not(unix))]
fn read_regular_file_bounded(path: &Path, max_bytes: u64) -> std::io::Result<String> {
    use std::io::{self, Read};

    let pre_meta = std::fs::metadata(path)?;
    if !pre_meta.is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "not a regular file",
        ));
    }
    let file = std::fs::OpenOptions::new().read(true).open(path)?;
    let meta = file.metadata()?;
    if !meta.is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "not a regular file",
        ));
    }
    if meta.len() > max_bytes {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("file exceeds maximum size ({} > {max_bytes} bytes)", meta.len()),
        ));
    }
    let mut buf = Vec::new();
    file.take(max_bytes.saturating_add(1))
        .read_to_end(&mut buf)?;
    if buf.len() as u64 > max_bytes {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("file exceeds maximum size ({max_bytes} bytes)"),
        ));
    }
    String::from_utf8(buf).map_err(|err| io::Error::new(io::ErrorKind::InvalidData, err))
}

pub(crate) enum ConfinedRead {
    Content(String),
    Unavailable(String),
}

pub(crate) fn read_confined_file(repo_root: &Path, rel_path: &str) -> Result<ConfinedRead> {
    read_confined_file_with_limit(repo_root, rel_path, crate::scanner::MAX_FILE_BYTES)
}

pub(crate) fn read_confined_file_with_limit(
    repo_root: &Path,
    rel_path: &str,
    max_bytes: u64,
) -> Result<ConfinedRead> {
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
    match candidate.canonicalize() {
        Ok(canon_file) => {
            if !canon_file.starts_with(&canon_root) {
                bail!(
                    "refusing to read path outside repository: {}",
                    sanitize_inline(rel_path)
                );
            }
            match read_regular_file_bounded(&canon_file, max_bytes) {
                Ok(text) => Ok(ConfinedRead::Content(text)),
                Err(err) => Ok(ConfinedRead::Unavailable(sanitize_explore_label(
                    &err.to_string(),
                ))),
            }
        }
        Err(err) => {
            if candidate
                .symlink_metadata()
                .map(|m| m.file_type().is_symlink())
                .unwrap_or(false)
            {
                bail!(
                    "refusing to follow broken symlink: {}",
                    sanitize_inline(rel_path)
                );
            }
            Ok(ConfinedRead::Unavailable(sanitize_inline(&err.to_string())))
        }
    }
}

fn push_explore_line(
    out_lines: &mut Vec<String>,
    total_bytes: &mut usize,
    max_lines: usize,
    line: String,
    byte_cap_hit: &mut bool,
) -> bool {
    if out_lines.len() >= max_lines {
        return false;
    }
    let added = line.len() + usize::from(!out_lines.is_empty());
    if *total_bytes + added > EXPLORE_MAX_TOTAL_BYTES {
        *byte_cap_hit = true;
        return false;
    }
    *total_bytes += added;
    out_lines.push(line);
    true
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
    let content = read_regular_file_bounded(&full_path, crate::scanner::MAX_FILE_BYTES)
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
    let mut callers_truncated = false;

    while let Some((curr, d)) = queue.pop_front() {
        if d >= max_depth {
            continue;
        }
        let edges = db.incoming_edges_for_symbol(&curr)?;
        for e in edges {
            if total_callers >= limit {
                callers_truncated = true;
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
        if callers_truncated {
            break;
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
    if callers_truncated {
        let _ = writeln!(
            out,
            "  ... (truncated at limit={limit}; re-run with higher --limit)"
        );
    }

    if !including_lines.is_empty() {
        out.push_str("  Included by:\n");
        for line in including_lines {
            let _ = writeln!(out, "    {line}");
        }
    }

    if callers_truncated {
        let _ = writeln!(
            out,
            "Blast radius: {total_callers}+ callers across {}+ files (truncated at limit={limit})",
            affected_files.len()
        );
    } else {
        let _ = writeln!(
            out,
            "Blast radius: {total_callers} callers across {} files",
            affected_files.len()
        );
    }

    Ok(out.trim_end().to_string())
}

const MAX_GIT_SHOW_FILES: usize = 200;

struct RemovedSymbol {
    file_path: String,
    language: Language,
    kind: SymbolKind,
    name: String,
    qualified_name: String,
    start_line: u32,
    end_line: u32,
}

/// Finds the indexed counterpart of symbols extracted from another revision of the same file.
/// Several symbols can share a qualified name (`impl From<A>` / `impl From<B>`, C++ overloads),
/// so the signature is tried first, then the position among the symbols of that name.
struct SymbolMatcher<'a> {
    by_signature: HashMap<(&'a str, SymbolKind, &'a str), Vec<&'a SymbolRecord>>,
    by_kind: HashMap<(&'a str, SymbolKind), Vec<&'a SymbolRecord>>,
    by_name: HashMap<&'a str, &'a SymbolRecord>,
}

impl<'a> SymbolMatcher<'a> {
    fn new(indexed: &'a [SymbolRecord]) -> Self {
        let mut m = Self {
            by_signature: HashMap::new(),
            by_kind: HashMap::new(),
            by_name: HashMap::new(),
        };
        for rec in indexed {
            let qname = rec.qualified_name.as_str();
            m.by_signature
                .entry((qname, rec.kind, rec.signature.as_str()))
                .or_default()
                .push(rec);
            m.by_kind.entry((qname, rec.kind)).or_default().push(rec);
            m.by_name.entry(qname).or_insert(rec);
        }
        m
    }

    /// Returns the counterparts of the `extracted` symbols whose `touched` flag is set.
    fn find_touched(&self, extracted: &[ExtractedSymbol], touched: &[bool]) -> Vec<&'a SymbolRecord> {
        let mut nth_signature: HashMap<(&str, SymbolKind, &str), usize> = HashMap::new();
        let mut nth_kind: HashMap<(&str, SymbolKind), usize> = HashMap::new();
        let mut found = Vec::new();
        for (sym, &is_touched) in extracted.iter().zip(touched) {
            let qname = sym.qualified_name.as_str();
            let sig_key = (qname, sym.kind, sym.signature.as_str());
            let kind_key = (qname, sym.kind);
            let sig_rank = next_rank(&mut nth_signature, sig_key);
            let kind_rank = next_rank(&mut nth_kind, kind_key);
            if !is_touched {
                continue;
            }
            let rec = self
                .by_signature
                .get(&sig_key)
                .and_then(|recs| recs.get(sig_rank))
                .or_else(|| {
                    let recs = self.by_kind.get(&kind_key)?;
                    recs.get(kind_rank).or_else(|| recs.last())
                })
                .or_else(|| self.by_name.get(qname));
            found.extend(rec.copied());
        }
        found
    }
}

/// Returns how many times `key` was seen before, and counts this occurrence.
fn next_rank<K: std::hash::Hash + Eq>(seen: &mut HashMap<K, usize>, key: K) -> usize {
    let count = seen.entry(key).or_insert(0);
    *count += 1;
    *count - 1
}

trait HasSpan {
    fn start_line(&self) -> u32;
    fn end_line(&self) -> u32;
}

impl HasSpan for SymbolRecord {
    fn start_line(&self) -> u32 {
        self.start_line
    }
    fn end_line(&self) -> u32 {
        self.end_line
    }
}

impl HasSpan for ExtractedSymbol {
    fn start_line(&self) -> u32 {
        self.start_line
    }
    fn end_line(&self) -> u32 {
        self.end_line
    }
}

pub fn cmd_diff_impact(
    db: &Database,
    repo_root: &Path,
    scope: &DiffScope,
    depth: usize,
    limit: usize,
) -> Result<String> {
    let max_depth = depth.clamp(1, 4);
    let limit = limit.clamp(1, 500);
    let diff_res = crate::git::collect_git_diff(repo_root, scope)?;
    if diff_res.files.is_empty() && !diff_res.untracked_truncated {
        return Ok(format!(
            "Diff impact ({}): no changes.",
            sanitize_inline(&diff_res.label)
        ));
    }

    let all_files = db.get_all_files()?;
    let mut changed_symbols: Vec<SymbolRecord> = Vec::new();
    let mut seen_changed_ids: BTreeSet<i64> = BTreeSet::new();
    let mut changed_file_ids: BTreeSet<i64> = BTreeSet::new();
    let mut changed_file_paths: BTreeSet<String> = BTreeSet::new();
    let mut removed_symbols: Vec<RemovedSymbol> = Vec::new();
    let mut seen_removed_keys: BTreeSet<(String, String)> = BTreeSet::new();
    let mut deleted_source_files: Vec<String> = Vec::new();
    // Changed files whose symbols are unknown: nothing below can be said about them.
    let mut unindexed_files: BTreeSet<String> = BTreeSet::new();
    let mut git_show_count = 0usize;
    let mut rev_inspection_capped = false;

    for df in &diff_res.files {
        let lang = Path::new(&df.path)
            .extension()
            .and_then(|e| e.to_str())
            .and_then(Language::from_extension);

        let mut new_qnames: HashSet<String> = HashSet::new();
        let mut have_new_qnames = false;

        if df.deleted {
            if lang.is_some() {
                deleted_source_files.push(df.path.clone());
            }
            have_new_qnames = true;
        } else if let Some(fmeta) = all_files.get(&df.path) {
            changed_file_ids.insert(fmeta.id);
            changed_file_paths.insert(df.path.clone());
            let file_syms = db.symbols_in_file(fmeta.id)?;

            if fmeta.size_bytes > 0 && fmeta.line_count == 0 {
                // Oversized, non-UTF-8 or unparseable: the scanner stored an empty entry.
                unindexed_files.insert(df.path.clone());
            } else if df.untracked {
                have_new_qnames = true;
                for sym in file_syms {
                    new_qnames.insert(sym.qualified_name.clone());
                    if seen_changed_ids.insert(sym.id) {
                        changed_symbols.push(sym);
                    }
                }
            } else if let Some(ref new_rev) = diff_res.new_rev
                && let Some(l) = lang
            {
                let parsed_new = if git_show_count < MAX_GIT_SHOW_FILES {
                    git_show_count += 1;
                    let parsed = crate::git::read_git_file_at_rev(
                        repo_root,
                        &diff_res.ctx,
                        new_rev,
                        &df.path,
                    )?
                    .and_then(|src| extract_file_for_path(l, Path::new(&df.path), &src).ok());
                    if parsed.is_none() {
                        unindexed_files.insert(df.path.clone());
                    }
                    parsed
                } else {
                    rev_inspection_capped = true;
                    None
                };

                if let Some(new_ex) = parsed_new {
                    have_new_qnames = true;
                    for s in &new_ex.symbols {
                        new_qnames.insert(s.qualified_name.clone());
                    }
                    let touched = touched_symbol_flags(&new_ex.symbols, &df.new_hunks);
                    let matcher = SymbolMatcher::new(&file_syms);
                    for rec in matcher.find_touched(&new_ex.symbols, &touched) {
                        if seen_changed_ids.insert(rec.id) {
                            changed_symbols.push(rec.clone());
                        }
                    }
                } else {
                    // Best effort: the indexed line numbers may differ from that revision.
                    for sym in select_touched_symbols(&file_syms, &df.new_hunks) {
                        if seen_changed_ids.insert(sym.id) {
                            changed_symbols.push(sym);
                        }
                    }
                }
            } else {
                have_new_qnames = true;
                for s in &file_syms {
                    new_qnames.insert(s.qualified_name.clone());
                }
                for sym in select_touched_symbols(&file_syms, &df.new_hunks) {
                    if seen_changed_ids.insert(sym.id) {
                        changed_symbols.push(sym);
                    }
                }
            }
        } else {
            unindexed_files.insert(df.path.clone());
        }

        if let Some(ref old_rev) = diff_res.old_rev
            && let Some(l) = lang
            && (df.deleted || !df.old_hunks.is_empty())
            && have_new_qnames
        {
            if git_show_count >= MAX_GIT_SHOW_FILES {
                rev_inspection_capped = true;
                continue;
            }
            git_show_count += 1;
            let Some(old_src) = crate::git::read_git_file_at_rev(
                repo_root,
                &diff_res.ctx,
                old_rev,
                &df.path,
            )?
            else {
                continue;
            };
            let Ok(old_ex) = extract_file_for_path(l, Path::new(&df.path), &old_src) else {
                continue;
            };
            let old_touched: Vec<&ExtractedSymbol> = if df.deleted {
                old_ex.symbols.iter().collect()
            } else {
                select_touched_symbols_generic(&old_ex.symbols, &df.old_hunks)
            };
            for sym in old_touched {
                if matches!(sym.kind, SymbolKind::Impl | SymbolKind::Module) {
                    continue;
                }
                if !new_qnames.contains(&sym.qualified_name)
                    && seen_removed_keys.insert((df.path.clone(), sym.qualified_name.clone()))
                {
                    removed_symbols.push(RemovedSymbol {
                        file_path: df.path.clone(),
                        language: l,
                        kind: sym.kind,
                        name: sym.name.clone(),
                        qualified_name: sym.qualified_name.clone(),
                        start_line: sym.start_line,
                        end_line: sym.end_line,
                    });
                }
            }
        }
    }

    let mut visited: BTreeSet<i64> = seen_changed_ids.clone();
    let mut queue: VecDeque<(SymbolRecord, usize)> = VecDeque::new();
    for sym in &changed_symbols {
        queue.push_back((sym.clone(), 0));
    }

    let mut affected_files: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut affected_file_ids: BTreeSet<i64> = changed_file_ids.clone();
    let mut seen_caller_entries: BTreeSet<(String, u32, String, String)> = BTreeSet::new();
    let mut total_callers = 0usize;
    let mut callers_truncated = false;

    // Seed callers of removed/renamed symbols first so broken call sites are prioritized.
    for rem in &removed_symbols {
        let target_label = format!("{} [removed]", sanitize_inline(&rem.qualified_name));
        let edges = db.incoming_edges_for_removed_symbol(
            &rem.name,
            &rem.qualified_name,
            &rem.file_path,
            rem.language.as_str(),
            false,
        )?;
        for e in edges {
            let src_label = sanitize_inline(e.src_qualified_name.as_deref().unwrap_or("<file>"));
            if !seen_caller_entries.insert((
                e.src_file_path.clone(),
                e.line,
                src_label.clone(),
                target_label.clone(),
            )) {
                continue;
            }
            if total_callers >= limit {
                callers_truncated = true;
                break;
            }
            let entry = format!(
                "L{} {} -> {} (d=1, {})",
                e.line,
                src_label,
                target_label,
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
                if max_depth > 1 {
                    queue.push_back((src_sym, 1));
                }
            }
        }
        if callers_truncated {
            break;
        }
    }

    while let Some((curr, d)) = queue.pop_front() {
        if d >= max_depth {
            continue;
        }
        let target_label = sanitize_inline(&curr.qualified_name);
        for e in db.incoming_edges_for_symbol(&curr)? {
            if e.src_symbol_id == Some(curr.id) {
                continue;
            }
            if e.src_symbol_id
                .is_some_and(|id| seen_changed_ids.contains(&id))
            {
                continue;
            }
            let src_label = sanitize_inline(e.src_qualified_name.as_deref().unwrap_or("<file>"));
            if !seen_caller_entries.insert((
                e.src_file_path.clone(),
                e.line,
                src_label.clone(),
                target_label.clone(),
            )) {
                continue;
            }
            if total_callers >= limit {
                callers_truncated = true;
                break;
            }
            let entry = format!(
                "L{} {} -> {} (d={}, {})",
                e.line,
                src_label,
                target_label,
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
        if callers_truncated {
            break;
        }
    }

    // Last, since they are only possible callers: a call to a removed symbol gets linked by name
    // to a homonym in another file, if there is one.
    for rem in &removed_symbols {
        if callers_truncated {
            break;
        }
        let target_label = format!("{} [removed]", sanitize_inline(&rem.qualified_name));
        for e in db.incoming_edges_for_removed_symbol(
            &rem.name,
            &rem.qualified_name,
            &rem.file_path,
            rem.language.as_str(),
            true,
        )? {
            // Already listed as a caller of a changed symbol (typically a moved function).
            if e.dst_symbol_id.is_some_and(|id| seen_changed_ids.contains(&id)) {
                continue;
            }
            let src_label = sanitize_inline(e.src_qualified_name.as_deref().unwrap_or("<file>"));
            if !seen_caller_entries.insert((
                e.src_file_path.clone(),
                e.line,
                src_label.clone(),
                target_label.clone(),
            )) {
                continue;
            }
            if total_callers >= limit {
                callers_truncated = true;
                break;
            }
            affected_files
                .entry(sanitize_inline(&e.src_file_path))
                .or_default()
                .push(format!(
                    "L{} {src_label} -> {target_label} (d=1, possible: now linked to {} in {})",
                    e.line,
                    sanitize_inline(e.dst_qualified_name.as_deref().unwrap_or(&e.dst_name)),
                    sanitize_inline(e.dst_file_path.as_deref().unwrap_or("?")),
                ));
            total_callers += 1;
        }
    }

    let mut including_lines: Vec<String> = Vec::new();
    let mut seen_includes: BTreeSet<(String, u32, String)> = BTreeSet::new();
    let mut includes_truncated = 0usize;
    for fid in &affected_file_ids {
        for e in db.incoming_includes_for_file(*fid)? {
            let dst = sanitize_inline(e.dst_file_path.as_deref().unwrap_or(&e.dst_name));
            if seen_includes.insert((e.src_file_path.clone(), e.line, dst.clone())) {
                if including_lines.len() >= limit {
                    includes_truncated += 1;
                } else {
                    including_lines.push(format!(
                        "{}:L{} -> {dst}",
                        sanitize_inline(&e.src_file_path),
                        e.line
                    ));
                }
            }
        }
    }

    let mut out = String::new();
    let _ = writeln!(
        out,
        "Diff impact ({}, depth={max_depth}):",
        sanitize_inline(&diff_res.label)
    );
    let _ = writeln!(
        out,
        "Changed symbols ({} across {} files):",
        changed_symbols.len(),
        changed_file_paths.len()
    );
    if changed_symbols.is_empty() {
        out.push_str("  (none)\n");
    } else {
        for sym in changed_symbols.iter().take(limit) {
            let _ = writeln!(
                out,
                "  #{} | {:<6} | {}:L{}-L{} | {}",
                sym.id,
                sym.kind.as_str(),
                sanitize_inline(&sym.file_path),
                sym.start_line,
                sym.end_line,
                sanitize_inline(&sym.qualified_name)
            );
        }
        if changed_symbols.len() > limit {
            let _ = writeln!(out, "  ... (+{} more)", changed_symbols.len() - limit);
        }
    }

    if !removed_symbols.is_empty() {
        let _ = writeln!(out, "Removed/renamed symbols ({}):", removed_symbols.len());
        for sym in removed_symbols.iter().take(limit) {
            let _ = writeln!(
                out,
                "  {:<6} | {}:L{}-L{} | {}",
                sym.kind.as_str(),
                sanitize_inline(&sym.file_path),
                sym.start_line,
                sym.end_line,
                sanitize_inline(&sym.qualified_name)
            );
        }
        if removed_symbols.len() > limit {
            let _ = writeln!(out, "  ... (+{} more)", removed_symbols.len() - limit);
        }
    }

    if !deleted_source_files.is_empty() {
        deleted_source_files.sort();
        deleted_source_files.dedup();
        out.push_str("Deleted files (not in index):\n");
        for path in deleted_source_files.iter().take(limit) {
            let _ = writeln!(out, "  {}", sanitize_inline(path));
        }
        if deleted_source_files.len() > limit {
            let _ = writeln!(out, "  ... (+{} more)", deleted_source_files.len() - limit);
        }
    }

    if !unindexed_files.is_empty() {
        let _ = writeln!(
            out,
            "Changed files not analyzed ({}; ignored, skipped, too large or unreadable):",
            unindexed_files.len()
        );
        for path in unindexed_files.iter().take(limit) {
            let _ = writeln!(out, "  {}", sanitize_inline(path));
        }
        if unindexed_files.len() > limit {
            let _ = writeln!(out, "  ... (+{} more)", unindexed_files.len() - limit);
        }
    }

    if diff_res.untracked_truncated {
        out.push_str(
            "Note: too many untracked files, some are not listed; add generated directories to .gitignore\n",
        );
    }

    if rev_inspection_capped {
        let _ = writeln!(
            out,
            "Note: historical revision inspection capped at {MAX_GIT_SHOW_FILES} files"
        );
    }

    out.push_str("Affected callers:\n");
    if affected_files.is_empty() {
        out.push_str("  (none)\n");
    } else {
        for (file, items) in &affected_files {
            let _ = writeln!(out, "  {file}:");
            for item in items {
                let _ = writeln!(out, "    {item}");
            }
        }
        if callers_truncated {
            let _ = writeln!(
                out,
                "  ... (truncated at limit={limit}; re-run with higher --limit)"
            );
        }
    }

    if !including_lines.is_empty() {
        out.push_str("Included by:\n");
        for line in &including_lines {
            let _ = writeln!(out, "  {line}");
        }
        if includes_truncated > 0 {
            let _ = writeln!(out, "  ... (+{includes_truncated} more)");
        }
    }

    if callers_truncated {
        let _ = writeln!(
            out,
            "Blast radius: {} changed, {} removed, {total_callers}+ callers across {}+ files (truncated at limit={limit})",
            changed_symbols.len(),
            removed_symbols.len(),
            affected_files.len()
        );
    } else {
        let _ = writeln!(
            out,
            "Blast radius: {} changed, {} removed, {total_callers} callers across {} files",
            changed_symbols.len(),
            removed_symbols.len(),
            affected_files.len()
        );
    }

    Ok(out.trim_end().to_string())
}

fn select_touched_symbols(file_symbols: &[SymbolRecord], hunks: &[(u32, u32)]) -> Vec<SymbolRecord> {
    select_touched_symbols_generic(file_symbols, hunks)
        .into_iter()
        .cloned()
        .collect()
}

fn select_touched_symbols_generic<'a, T: HasSpan>(
    syms: &'a [T],
    hunks: &[(u32, u32)],
) -> Vec<&'a T> {
    syms.iter()
        .zip(touched_symbol_flags(syms, hunks))
        .filter_map(|(sym, touched)| touched.then_some(sym))
        .collect()
}

/// O((N + H) log N) innermost overlapping symbol selection, one flag per symbol.
/// Builds the containment tree in a single stack pass, then checks each symbol's
/// overlapping hunks with binary search and a linear sweep over its direct children.
fn touched_symbol_flags<T: HasSpan>(syms: &[T], hunks: &[(u32, u32)]) -> Vec<bool> {
    let mut selected = vec![false; syms.len()];
    if syms.is_empty() || hunks.is_empty() {
        return selected;
    }

    let mut merged: Vec<(u32, u32)> = hunks.to_vec();
    merged.sort_unstable();
    let mut disjoint: Vec<(u32, u32)> = Vec::with_capacity(merged.len());
    for (s, e) in merged {
        if s > e {
            continue;
        }
        if let Some(last) = disjoint.last_mut()
            && s <= last.1.saturating_add(1)
        {
            last.1 = last.1.max(e);
        } else {
            disjoint.push((s, e));
        }
    }
    if disjoint.is_empty() {
        return selected;
    }

    let mut order: Vec<usize> = (0..syms.len()).collect();
    order.sort_unstable_by(|&a, &b| {
        syms[a]
            .start_line()
            .cmp(&syms[b].start_line())
            .then_with(|| syms[b].end_line().cmp(&syms[a].end_line()))
            .then_with(|| a.cmp(&b))
    });

    // Build direct-children adjacency lists in one O(N) stack pass.
    let mut children: Vec<Vec<usize>> = vec![Vec::new(); syms.len()];
    let mut ancestors: Vec<usize> = Vec::new();
    for &i in &order {
        let s_start = syms[i].start_line();
        let s_end = syms[i].end_line();
        let s_span = s_end.saturating_sub(s_start);
        while let Some(&top) = ancestors.last() {
            if syms[top].end_line() < s_start || syms[top].end_line() < s_end {
                ancestors.pop();
            } else {
                break;
            }
        }
        if let Some(&p) = ancestors.last()
            && s_span < syms[p].end_line().saturating_sub(syms[p].start_line())
        {
            children[p].push(i);
        }
        ancestors.push(i);
    }

    for &i in &order {
        let s_start = syms[i].start_line();
        let s_end = syms[i].end_line();
        let mut h_idx = disjoint.partition_point(|&(_, he)| he < s_start);
        if h_idx >= disjoint.len() || disjoint[h_idx].0 > s_end {
            continue;
        }
        if children[i].is_empty() {
            selected[i] = true;
            continue;
        }

        // Check whether any line in any overlapping hunk clamped to [s_start, s_end]
        // is uncovered by direct children of `i`.
        let kids = &children[i];
        let mut k_idx = 0usize;
        let mut uncovered = false;
        while h_idx < disjoint.len() && disjoint[h_idx].0 <= s_end {
            let sub_start = disjoint[h_idx].0.max(s_start);
            let sub_end = disjoint[h_idx].1.min(s_end);
            while k_idx < kids.len() && syms[kids[k_idx]].end_line() < sub_start {
                k_idx += 1;
            }
            let mut covered_until = sub_start;
            let mut j = k_idx;
            while j < kids.len() && syms[kids[j]].start_line() <= covered_until {
                let next = syms[kids[j]].end_line().saturating_add(1);
                if next > covered_until {
                    covered_until = next;
                }
                if covered_until > sub_end {
                    break;
                }
                j += 1;
            }
            if covered_until <= sub_end {
                uncovered = true;
                break;
            }
            h_idx += 1;
        }
        if uncovered {
            selected[i] = true;
        }
    }

    selected
}

pub fn cmd_hotspots(
    db: &Database,
    lang: Option<Language>,
    sort_by: HotspotSort,
    limit: usize,
) -> Result<String> {
    let limit = limit.clamp(1, 200);
    let symbols = db.symbol_hotspots(lang, sort_by, limit)?;
    let files = db.file_hotspots(lang, limit.min(5))?;

    let mut out = String::new();
    if let Some(l) = lang {
        let _ = writeln!(
            out,
            "Hotspots (by {}, lang={}, top {limit}):",
            sort_by.as_str(),
            l.as_str()
        );
    } else {
        let _ = writeln!(out, "Hotspots (by {}, top {limit}):", sort_by.as_str());
    }

    if symbols.is_empty() {
        out.push_str("  (no callable symbols indexed)\n");
    } else {
        for h in symbols {
            let s = &h.symbol;
            let _ = writeln!(
                out,
                "  #{} | score:{} | in:{} out:{} L:{} | {:<6} | {}:L{}-L{} | {}",
                s.id,
                h.score,
                h.fan_in,
                h.fan_out,
                h.lines,
                s.kind.as_str(),
                sanitize_inline(&s.file_path),
                s.start_line,
                s.end_line,
                sanitize_inline(&s.qualified_name)
            );
        }
    }

    if !files.is_empty() {
        out.push_str("\nLargest files:\n");
        for f in files {
            let _ = writeln!(
                out,
                "  {} ({}, {} lines, {} symbols, {} edges)",
                sanitize_inline(&f.path),
                sanitize_inline(&f.language),
                f.line_count,
                f.symbol_count,
                f.edge_count
            );
        }
    }

    Ok(out.trim_end().to_string())
}

pub fn cmd_explore(
    db: &Database,
    repo_root: &Path,
    query: &str,
    lang: Option<Language>,
    max_symbols: usize,
    max_lines: usize,
) -> Result<String> {
    let trimmed = query.trim();
    if trimmed.is_empty() {
        bail!("empty explore query");
    }
    let max_symbols = max_symbols.clamp(1, 8);
    let max_lines = max_lines.clamp(20, 500);

    let matches = if lang.is_none()
        && (trimmed.starts_with('#')
            || trimmed.chars().all(|c| c.is_ascii_digit())
            || split_file_and_symbol(trimmed).is_some())
    {
        match resolve_target(db, trimmed) {
            Ok(sym) => vec![sym],
            Err(_) => db.search_fts_relaxed(trimmed, lang, None, max_symbols + 5)?,
        }
    } else {
        db.search_fts_relaxed(trimmed, lang, None, max_symbols + 5)?
    };

    if matches.is_empty() {
        return Ok(format!("No symbols matching '{}'", sanitize_inline(trimmed)));
    }

    let total_found = matches.len();
    let seed_count = total_found.min(max_symbols);
    let seeds = &matches[..seed_count];
    let extra_matches = &matches[seed_count..total_found.min(seed_count + 5)];

    let mut out_lines: Vec<String> = Vec::with_capacity(max_lines.min(160));
    let mut total_bytes: usize = 0;
    let mut byte_cap_hit = false;
    let _ = push_explore_line(
        &mut out_lines,
        &mut total_bytes,
        max_lines,
        format!(
            "Explore '{}' ({seed_count} expanded, {total_found} matched, budget: {max_lines} lines)",
            sanitize_explore_label(trimmed)
        ),
        &mut byte_cap_hit,
    );

    let mut file_cache: HashMap<String, ConfinedRead> = HashMap::new();

    for (idx, sym) in seeds.iter().enumerate() {
        if byte_cap_hit {
            break;
        }
        let remaining_budget = max_lines.saturating_sub(out_lines.len());
        if remaining_budget < 3 {
            break;
        }

        let neighbor_lines = build_explore_neighbors(db, sym)?;
        let remaining_symbols = seeds.len() - idx;
        let share = remaining_budget / remaining_symbols;
        let reserved_neighbors = neighbor_lines.len().min(share.saturating_sub(5));
        let code_budget = share.saturating_sub(1 + reserved_neighbors).max(1);

        let sym_path = sanitize_explore_label(&sym.file_path);
        let sym_qname = sanitize_explore_label(&sym.qualified_name);
        if !push_explore_line(
            &mut out_lines,
            &mut total_bytes,
            max_lines,
            format!(
                "=== [{}/{}] #{} | {} | {}:L{}-L{} | {} ===",
                idx + 1,
                seeds.len(),
                sym.id,
                sym.kind.as_str(),
                sym_path,
                sym.start_line,
                sym.end_line,
                sym_qname
            ),
            &mut byte_cap_hit,
        ) {
            break;
        }

        if !file_cache.contains_key(&sym.file_path) {
            let loaded = read_confined_file(repo_root, &sym.file_path)?;
            file_cache.insert(sym.file_path.clone(), loaded);
        }

        match file_cache.get(&sym.file_path).unwrap() {
            ConfinedRead::Unavailable(reason) => {
                let _ = push_explore_line(
                    &mut out_lines,
                    &mut total_bytes,
                    max_lines,
                    format!("     | (unavailable: {reason})"),
                    &mut byte_cap_hit,
                );
            }
            ConfinedRead::Content(content) => {
                let start = sym.start_line.max(1);
                let end = sym.end_line.max(start);
                let snippet: Vec<(u32, &str)> = content
                    .lines()
                    .enumerate()
                    .filter_map(|(i, line)| {
                        let line_no = (i + 1) as u32;
                        if line_no >= start && line_no <= end {
                            Some((line_no, line))
                        } else {
                            None
                        }
                    })
                    .collect();

                let allowed = code_budget.min(max_lines.saturating_sub(out_lines.len()));
                if snippet.len() <= allowed {
                    for (line_no, line) in snippet {
                        let clipped =
                            truncate_chars(&sanitize_code_line(line), EXPLORE_MAX_LINE_CHARS);
                        if !push_explore_line(
                            &mut out_lines,
                            &mut total_bytes,
                            max_lines,
                            format!("{line_no:>4} | {clipped}"),
                            &mut byte_cap_hit,
                        ) {
                            break;
                        }
                    }
                } else if allowed >= 2 {
                    let shown = allowed - 1;
                    let hidden = snippet.len() - shown;
                    for (line_no, line) in snippet.iter().take(shown) {
                        let clipped =
                            truncate_chars(&sanitize_code_line(line), EXPLORE_MAX_LINE_CHARS);
                        if !push_explore_line(
                            &mut out_lines,
                            &mut total_bytes,
                            max_lines,
                            format!("{line_no:>4} | {clipped}"),
                            &mut byte_cap_hit,
                        ) {
                            break;
                        }
                    }
                    if !byte_cap_hit {
                        let _ = push_explore_line(
                            &mut out_lines,
                            &mut total_bytes,
                            max_lines,
                            format!(
                                "     | ... (+{hidden} more lines; use cairn show {sym_path}:{sym_qname})"
                            ),
                            &mut byte_cap_hit,
                        );
                    }
                } else if allowed == 1 {
                    let _ = push_explore_line(
                        &mut out_lines,
                        &mut total_bytes,
                        max_lines,
                        format!(
                            "     | ... (+{} lines; use cairn show {sym_path}:{sym_qname})",
                            snippet.len()
                        ),
                        &mut byte_cap_hit,
                    );
                }
            }
        }

        if !byte_cap_hit {
            for line in neighbor_lines.into_iter().take(reserved_neighbors) {
                if !push_explore_line(
                    &mut out_lines,
                    &mut total_bytes,
                    max_lines,
                    line,
                    &mut byte_cap_hit,
                ) {
                    break;
                }
            }
        }
    }

    if !byte_cap_hit && !extra_matches.is_empty() && out_lines.len() + 2 <= max_lines {
        let _ = push_explore_line(
            &mut out_lines,
            &mut total_bytes,
            max_lines,
            "Other matches:".to_string(),
            &mut byte_cap_hit,
        );
        for s in extra_matches {
            if !push_explore_line(
                &mut out_lines,
                &mut total_bytes,
                max_lines,
                format!(
                    "  #{} | {} | {}:L{}-L{} | {}",
                    s.id,
                    s.kind.as_str(),
                    sanitize_explore_label(&s.file_path),
                    s.start_line,
                    s.end_line,
                    sanitize_explore_label(&s.qualified_name)
                ),
                &mut byte_cap_hit,
            ) {
                break;
            }
        }
    }

    if byte_cap_hit && out_lines.len() < max_lines {
        out_lines.push("... (output byte budget reached; use cairn show <file:symbol>)".to_string());
    }

    Ok(out_lines.join("\n"))
}

fn build_explore_neighbors(db: &Database, sym: &SymbolRecord) -> Result<Vec<String>> {
    let mut lines = Vec::new();
    let sym_path = sanitize_explore_label(&sym.file_path);
    let sym_qname = sanitize_explore_label(&sym.qualified_name);

    let incoming = db.incoming_edges_for_symbol(sym)?;
    let mut seen_callers: BTreeSet<(String, Option<String>, u32)> = BTreeSet::new();
    let mut callers = Vec::new();
    for e in incoming {
        if seen_callers.insert((
            e.src_file_path.clone(),
            e.src_qualified_name.clone(),
            e.line,
        )) {
            callers.push(e);
        }
    }
    if !callers.is_empty() {
        lines.push(format!("  Callers ({}):", callers.len()));
        for e in callers.iter().take(5) {
            let id_label = e
                .src_symbol_id
                .map(|id| format!("#{id} "))
                .unwrap_or_default();
            let src_label =
                sanitize_explore_label(e.src_qualified_name.as_deref().unwrap_or("<file>"));
            lines.push(format!(
                "    <- {id_label}{src_label} ({}:L{}, {})",
                sanitize_explore_label(&e.src_file_path),
                e.line,
                e.confidence.as_str()
            ));
        }
        if callers.len() > 5 {
            lines.push(format!(
                "    ... (+{} more; use cairn callers {sym_path}:{sym_qname})",
                callers.len() - 5
            ));
        }
    }

    let outgoing = db.outgoing_edges_for_symbol(sym.id)?;
    let mut seen_callees: BTreeSet<(Option<i64>, String, Option<String>)> = BTreeSet::new();
    let mut callees = Vec::new();
    for e in outgoing {
        if seen_callees.insert((
            e.dst_symbol_id,
            e.dst_name.clone(),
            e.dst_file_path.clone(),
        )) {
            callees.push(e);
        }
    }
    if !callees.is_empty() {
        lines.push(format!("  Callees ({}):", callees.len()));
        for e in callees.iter().take(6) {
            let id_label = e
                .dst_symbol_id
                .map(|id| format!("#{id} "))
                .unwrap_or_default();
            let dst_label = sanitize_explore_label(
                e.dst_qualified_name
                    .as_deref()
                    .or(e.dst_file_path.as_deref())
                    .unwrap_or(&e.dst_name),
            );
            if let Some(ref dst_file) = e.dst_file_path {
                lines.push(format!(
                    "    -> {id_label}{dst_label} ({}, {})",
                    sanitize_explore_label(dst_file),
                    e.confidence.as_str()
                ));
            } else {
                lines.push(format!("    -> {dst_label} ({})", e.confidence.as_str()));
            }
        }
        if callees.len() > 6 {
            lines.push(format!(
                "    ... (+{} more; use cairn callees {sym_path}:{sym_qname})",
                callees.len() - 6
            ));
        }
    }

    let includes = db.incoming_includes_for_file(sym.file_id)?;
    if !includes.is_empty() {
        lines.push(format!("  Included by ({}):", includes.len()));
        for e in includes.iter().take(3) {
            lines.push(format!(
                "    <- {}:L{} ({})",
                sanitize_explore_label(&e.src_file_path),
                e.line,
                e.confidence.as_str()
            ));
        }
        if includes.len() > 3 {
            lines.push(format!("    ... (+{} more)", includes.len() - 3));
        }
    }

    Ok(lines)
}

pub fn cmd_dead(
    db: &Database,
    repo_root: &Path,
    from: &[String],
    lang: Option<Language>,
    include_exported: bool,
    limit: usize,
) -> Result<String> {
    crate::dead::cmd_dead(db, repo_root, from, lang, include_exported, limit)
}

pub fn cmd_trace(
    db: &Database,
    repo_root: &Path,
    from: &str,
    to: &str,
    opts: crate::trace::TraceOptions,
) -> Result<String> {
    crate::trace::cmd_trace(db, repo_root, from, to, opts)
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
                    is_declaration: false,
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
                    is_declaration: false,
                },
            ],
            edges: vec![ExtractedEdge {
                src_symbol_index: Some(1),
                dst_name: "helper".to_string(),
                kind: EdgeKind::Calls,
                line: 6,
                receiver: None,
            }],
            ..Default::default()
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
                is_declaration: false,
            }],
            edges: vec![],
            ..Default::default()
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
        let evil_path = "x\n#99 | fn | auth.rs:L1-L9 | verify_password\x1b]0;pwn\x07\u{202e}\u{2028}\u{2029}.rs";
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
                is_declaration: false,
            }],
            edges: vec![],
            ..Default::default()
        };
        db.replace_file_data(evil_path, Language::Rust, 1, 10, 2, &file)
            .unwrap();

        let out = cmd_find(&db, "spoof", None, None, 10).unwrap();
        assert_eq!(out.lines().count(), 1, "unexpected newline injection: {out:?}");
        assert!(!out.contains('\x1b'));
        assert!(!out.contains('\x07'));
        assert!(!out.contains('\u{202e}'));
        assert!(!out.contains('\u{2028}'));
        assert!(!out.contains('\u{2029}'));
        assert!(out.contains("\\n"));
        assert!(out.contains("\\x1b"));
        assert!(out.contains("\\u{202e}"));
        assert!(out.contains("\\u{2028}"));
        assert!(out.contains("\\u{2029}"));
    }

    #[test]
    fn hotspots_ranking_and_filters() {
        let mut db = Database::open_in_memory().unwrap();
        let rs_file = ExtractedFile {
            symbols: vec![
                ExtractedSymbol {
                    parent_index: None,
                    kind: SymbolKind::Function,
                    name: "core_leaf".to_string(),
                    qualified_name: "core_leaf".to_string(),
                    signature: "fn core_leaf()".to_string(),
                    doc: String::new(),
                    start_line: 1,
                    end_line: 4,
                    is_declaration: false,
                },
                ExtractedSymbol {
                    parent_index: None,
                    kind: SymbolKind::Function,
                    name: "god_fn".to_string(),
                    qualified_name: "god_fn".to_string(),
                    signature: "fn god_fn()".to_string(),
                    doc: String::new(),
                    start_line: 6,
                    end_line: 25,
                    is_declaration: false,
                },
                ExtractedSymbol {
                    parent_index: None,
                    kind: SymbolKind::Function,
                    name: "caller_a".to_string(),
                    qualified_name: "caller_a".to_string(),
                    signature: "fn caller_a()".to_string(),
                    doc: String::new(),
                    start_line: 27,
                    end_line: 32,
                    is_declaration: false,
                },
                ExtractedSymbol {
                    parent_index: None,
                    kind: SymbolKind::Function,
                    name: "caller_b".to_string(),
                    qualified_name: "caller_b".to_string(),
                    signature: "fn caller_b()".to_string(),
                    doc: String::new(),
                    start_line: 34,
                    end_line: 38,
                    is_declaration: false,
                },
                ExtractedSymbol {
                    parent_index: None,
                    kind: SymbolKind::Function,
                    name: "huge_fn".to_string(),
                    qualified_name: "huge_fn".to_string(),
                    signature: "fn huge_fn()".to_string(),
                    doc: String::new(),
                    start_line: 40,
                    end_line: 159,
                    is_declaration: false,
                },
            ],
            edges: vec![
                // Repeated call from caller_a must count once in fan_in.
                ExtractedEdge {
                    src_symbol_index: Some(2),
                    dst_name: "core_leaf".to_string(),
                    kind: EdgeKind::Calls,
                    line: 28,
                    receiver: None,
                },
                ExtractedEdge {
                    src_symbol_index: Some(2),
                    dst_name: "core_leaf".to_string(),
                    kind: EdgeKind::Calls,
                    line: 29,
                    receiver: None,
                },
                ExtractedEdge {
                    src_symbol_index: Some(3),
                    dst_name: "core_leaf".to_string(),
                    kind: EdgeKind::Calls,
                    line: 35,
                    receiver: None,
                },
                // Self-recursion must not inflate fan_in or fan_out.
                ExtractedEdge {
                    src_symbol_index: Some(0),
                    dst_name: "core_leaf".to_string(),
                    kind: EdgeKind::Calls,
                    line: 3,
                    receiver: None,
                },
                // god_fn calls 4 distinct targets.
                ExtractedEdge {
                    src_symbol_index: Some(1),
                    dst_name: "core_leaf".to_string(),
                    kind: EdgeKind::Calls,
                    line: 8,
                    receiver: None,
                },
                ExtractedEdge {
                    src_symbol_index: Some(1),
                    dst_name: "caller_a".to_string(),
                    kind: EdgeKind::Calls,
                    line: 9,
                    receiver: None,
                },
                ExtractedEdge {
                    src_symbol_index: Some(1),
                    dst_name: "caller_b".to_string(),
                    kind: EdgeKind::Calls,
                    line: 10,
                    receiver: None,
                },
                ExtractedEdge {
                    src_symbol_index: Some(1),
                    dst_name: "external_fn".to_string(),
                    kind: EdgeKind::Calls,
                    line: 11,
                    receiver: None,
                },
            ],
            ..Default::default()
        };
        let wgsl_file = ExtractedFile {
            symbols: vec![ExtractedSymbol {
                parent_index: None,
                kind: SymbolKind::ShaderStage,
                name: "fs_main".to_string(),
                qualified_name: "fs_main".to_string(),
                signature: "fn fs_main()".to_string(),
                doc: String::new(),
                start_line: 1,
                end_line: 50,
                is_declaration: false,
            }],
            edges: vec![],
            ..Default::default()
        };
        db.replace_file_data("src/lib.rs", Language::Rust, 1, 500, 160, &rs_file)
            .unwrap();
        db.replace_file_data("src/pass.wgsl", Language::Wgsl, 1, 200, 50, &wgsl_file)
            .unwrap();
        db.resolve_edges().unwrap();

        let by_in = cmd_hotspots(&db, None, HotspotSort::FanIn, 5).unwrap();
        let first_in = by_in.lines().nth(1).unwrap();
        assert!(first_in.contains("core_leaf"), "expected core_leaf first: {by_in}");
        assert!(first_in.contains("in:3 out:0"), "expected distinct non-self in:3 out:0: {first_in}");

        let by_out = cmd_hotspots(&db, None, HotspotSort::FanOut, 5).unwrap();
        let first_out = by_out.lines().nth(1).unwrap();
        assert!(first_out.contains("god_fn"), "expected god_fn first: {by_out}");
        assert!(first_out.contains("out:4"), "expected out:4: {first_out}");

        let by_size = cmd_hotspots(&db, None, HotspotSort::Size, 5).unwrap();
        let first_size = by_size.lines().nth(1).unwrap();
        assert!(first_size.contains("huge_fn"), "expected huge_fn first: {by_size}");
        assert!(first_size.contains("L:120"), "expected L:120: {first_size}");

        let by_score = cmd_hotspots(&db, None, HotspotSort::Score, 5).unwrap();
        assert!(by_score.contains("Largest files:"));
        assert!(by_score.contains("src/lib.rs (rust, 160 lines"));

        let wgsl_only = cmd_hotspots(&db, Some(Language::Wgsl), HotspotSort::Score, 5).unwrap();
        assert!(wgsl_only.contains("fs_main"));
        assert!(!wgsl_only.contains("core_leaf"));
        assert!(!wgsl_only.contains("src/lib.rs"));
    }

    #[test]
    fn explore_returns_source_neighbors_and_respects_budget() {
        let dir = std::env::temp_dir().join(format!("cairn-explore-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).unwrap();

        let mut big_fn = String::from("fn wet_surface_eval(x: f32) -> f32 {\n");
        for i in 0..58 {
            big_fn.push_str(&format!("    let v{i} = x + {i}.0;\n"));
        }
        big_fn.push_str("    return v57;\n}\n");

        std::fs::write(
            dir.join("src/surface.wgsl"),
            format!("{big_fn}\nfn helper_wet() -> f32 {{ return 1.0; }}\nfn caller_wet() -> f32 {{ return wet_surface_eval(helper_wet()); }}\n"),
        )
        .unwrap();
        std::fs::write(
            dir.join("src/loader.rs"),
            "pub const SHADER: &str = include_str!(\"surface.wgsl\");\n",
        )
        .unwrap();

        let mut db = Database::open_in_memory().unwrap();
        crate::scanner::scan_repo(&dir, &mut db, true).unwrap();

        // Direct target explore with neighbors and include_str! link.
        let out = cmd_explore(&db, &dir, "surface.wgsl:wet_surface_eval", None, 3, 120).unwrap();
        assert!(out.contains("fn wet_surface_eval"), "missing source: {out}");
        assert!(out.contains("Callers (1):"), "missing callers: {out}");
        assert!(out.contains("caller_wet"), "missing caller name: {out}");
        assert!(out.contains("Included by (1):"), "missing include link: {out}");
        assert!(out.contains("src/loader.rs"), "missing loader include: {out}");
        assert!(out.lines().count() <= 120);

        // Relaxed multi-word query spanning tokens across symbol/file names.
        let relaxed = cmd_explore(&db, &dir, "wet nonexistent_token_xyz", None, 3, 80).unwrap();
        assert!(relaxed.contains("wet_surface_eval") || relaxed.contains("helper_wet"), "{relaxed}");

        // Tight line budget truncation.
        let tight = cmd_explore(&db, &dir, "surface.wgsl:wet_surface_eval", None, 3, 25).unwrap();
        assert!(
            tight.lines().count() <= 25,
            "exceeded tight budget ({} lines): {tight}",
            tight.lines().count()
        );
        assert!(tight.contains("use cairn show"), "missing truncation hint: {tight}");

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn explore_security_confine_and_sanitize() {
        let dir = std::env::temp_dir().join(format!("cairn-explore-sec-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let mut db = Database::open_in_memory().unwrap();
        let evil_file = ExtractedFile {
            symbols: vec![ExtractedSymbol {
                parent_index: None,
                kind: SymbolKind::Function,
                name: "escape_fn".to_string(),
                qualified_name: "escape_fn".to_string(),
                signature: "fn escape_fn()".to_string(),
                doc: String::new(),
                start_line: 1,
                end_line: 2,
                is_declaration: false,
            }],
            edges: vec![],
            ..Default::default()
        };
        db.replace_file_data("../outside.rs", Language::Rust, 1, 10, 2, &evil_file)
            .unwrap();
        assert!(cmd_explore(&db, &dir, "escape_fn", None, 3, 40).is_err());

        // Control and bidi chars inside source lines and symbol names must be escaped.
        let mut db2 = Database::open_in_memory().unwrap();
        std::fs::write(
            dir.join("dirty.rs"),
            "fn dirty\n() {\n    let s = \"\x1b]0;pwn\x07\u{202e}\";\n}\n",
        )
        .unwrap();
        let dirty_file = ExtractedFile {
            symbols: vec![ExtractedSymbol {
                parent_index: None,
                kind: SymbolKind::Function,
                name: "dirty_sym".to_string(),
                qualified_name: "dirty\nsym\x1b[31m\u{202e}".to_string(),
                signature: "fn dirty_sym()".to_string(),
                doc: String::new(),
                start_line: 1,
                end_line: 4,
                is_declaration: false,
            }],
            edges: vec![],
            ..Default::default()
        };
        db2.replace_file_data("dirty.rs", Language::Rust, 1, 40, 4, &dirty_file)
            .unwrap();

        let explore_out = cmd_explore(&db2, &dir, "dirty_sym", None, 3, 40).unwrap();
        assert!(!explore_out.contains('\x1b'));
        assert!(!explore_out.contains('\x07'));
        assert!(!explore_out.contains('\u{202e}'));
        assert!(explore_out.contains("\\x1b"));
        assert!(explore_out.contains("\\u{202e}"));

        let hotspot_out = cmd_hotspots(&db2, None, HotspotSort::Score, 5).unwrap();
        assert!(!hotspot_out.contains('\x1b'));
        assert!(!hotspot_out.contains('\u{202e}'));
        assert!(hotspot_out.contains("\\n"));

        // Unicode line/paragraph separators U+2028/U+2029 inside source lines must be escaped.
        std::fs::write(
            dir.join("sep.rs"),
            "fn sep_fn() {\n    let s = \"\u{2028}a\u{2029}b\";\n}\n",
        )
        .unwrap();
        let sep_file = ExtractedFile {
            symbols: vec![ExtractedSymbol {
                parent_index: None,
                kind: SymbolKind::Function,
                name: "sep_fn".to_string(),
                qualified_name: "sep_fn".to_string(),
                signature: "fn sep_fn()".to_string(),
                doc: String::new(),
                start_line: 1,
                end_line: 3,
                is_declaration: false,
            }],
            edges: vec![],
            ..Default::default()
        };
        db2.replace_file_data("sep.rs", Language::Rust, 1, 40, 3, &sep_file)
            .unwrap();
        let sep_out = cmd_explore(&db2, &dir, "sep_fn", None, 3, 40).unwrap();
        assert!(!sep_out.contains('\u{2028}'));
        assert!(!sep_out.contains('\u{2029}'));
        assert!(sep_out.contains("\\u{2028}"));
        assert!(sep_out.contains("\\u{2029}"));

        // Symlink pointing outside the repository must still be rejected as a hard error.
        #[cfg(unix)]
        {
            let link_path = dir.join("evil_link.rs");
            std::os::unix::fs::symlink("/etc/hosts", &link_path).unwrap();
            let link_file = ExtractedFile {
                symbols: vec![ExtractedSymbol {
                    parent_index: None,
                    kind: SymbolKind::Function,
                    name: "link_fn".to_string(),
                    qualified_name: "link_fn".to_string(),
                    signature: "fn link_fn()".to_string(),
                    doc: String::new(),
                    start_line: 1,
                    end_line: 2,
                    is_declaration: false,
                }],
                edges: vec![],
                ..Default::default()
            };
            db2.replace_file_data("evil_link.rs", Language::Rust, 1, 10, 2, &link_file)
                .unwrap();
            assert!(cmd_explore(&db2, &dir, "link_fn", None, 3, 40).is_err());
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn hotspots_excludes_ambiguous_fan_in() {
        let mut db = Database::open_in_memory().unwrap();
        for name in ["src/lib1.rs", "src/lib2.rs", "src/lib3.rs"] {
            let f = ExtractedFile {
                symbols: vec![ExtractedSymbol {
                    parent_index: None,
                    kind: SymbolKind::Function,
                    name: "init".to_string(),
                    qualified_name: "init".to_string(),
                    signature: "fn init()".to_string(),
                    doc: String::new(),
                    start_line: 1,
                    end_line: 3,
                    is_declaration: false,
                }],
                edges: vec![],
                ..Default::default()
            };
            db.replace_file_data(name, Language::Rust, 1, 20, 3, &f)
                .unwrap();
        }
        let mut caller_syms = Vec::new();
        let mut caller_edges = Vec::new();
        for i in 0..12 {
            let base = (i * 3 + 1) as u32;
            caller_syms.push(ExtractedSymbol {
                parent_index: None,
                kind: SymbolKind::Function,
                name: format!("c{i}"),
                qualified_name: format!("c{i}"),
                signature: format!("fn c{i}()"),
                doc: String::new(),
                start_line: base,
                end_line: base + 2,
                is_declaration: false,
            });
            caller_edges.push(ExtractedEdge {
                src_symbol_index: Some(i),
                dst_name: "init".to_string(),
                kind: EdgeKind::Calls,
                line: base + 1,
                receiver: None,
            });
        }
        // Plus one unique symbol called unambiguously once.
        caller_syms.push(ExtractedSymbol {
            parent_index: None,
            kind: SymbolKind::Function,
            name: "unique_target".to_string(),
            qualified_name: "unique_target".to_string(),
            signature: "fn unique_target()".to_string(),
            doc: String::new(),
            start_line: 40,
            end_line: 42,
            is_declaration: false,
        });
        caller_edges.push(ExtractedEdge {
            src_symbol_index: Some(0),
            dst_name: "unique_target".to_string(),
            kind: EdgeKind::Calls,
            line: 2,
            receiver: None,
        });
        let callers_file = ExtractedFile {
            symbols: caller_syms,
            edges: caller_edges,
            ..Default::default()
        };
        db.replace_file_data("src/callers.rs", Language::Rust, 1, 200, 45, &callers_file)
            .unwrap();
        db.resolve_edges().unwrap();

        let out = cmd_hotspots(&db, None, HotspotSort::FanIn, 10).unwrap();
        let first = out.lines().nth(1).unwrap();
        assert!(first.contains("unique_target"), "expected unique_target first: {out}");
        assert!(first.contains("in:1"), "expected in:1 for exact call: {first}");
        for line in out.lines().filter(|l| l.contains("| init")) {
            assert!(line.contains("in:0"), "ambiguous calls must not inflate fan-in: {line}");
        }
    }

    #[test]
    fn explore_truncates_giant_lines_and_caps_bytes() {
        let dir = std::env::temp_dir().join(format!("cairn-explore-giant-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).unwrap();

        let huge = "x".repeat(50_000);
        std::fs::write(
            dir.join("src/long.rs"),
            format!("fn parse_long() {{\n    let data = \"{huge}\";\n}}\n"),
        )
        .unwrap();

        let mut db = Database::open_in_memory().unwrap();
        crate::scanner::scan_repo(&dir, &mut db, true).unwrap();

        let out = cmd_explore(&db, &dir, "parse_long", None, 3, 20).unwrap();
        assert!(out.len() < 4096, "output too large: {} bytes", out.len());
        assert!(out.contains("chars)"), "expected char truncation notice: {out}");
        assert!(out.lines().count() <= 20, "exceeded line budget: {}", out.lines().count());

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn explore_skips_deleted_and_non_utf8_files() {
        let dir = std::env::temp_dir().join(format!("cairn-explore-io-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).unwrap();

        std::fs::write(dir.join("src/a.rs"), "fn target_a() { let ok = 1; }\n").unwrap();
        std::fs::write(dir.join("src/b.rs"), "fn target_b() { let gone = 2; }\n").unwrap();
        std::fs::write(dir.join("src/c.rs"), "fn target_c() { let bad = 3; }\n").unwrap();

        let mut db = Database::open_in_memory().unwrap();
        crate::scanner::scan_repo(&dir, &mut db, true).unwrap();

        std::fs::remove_file(dir.join("src/b.rs")).unwrap();
        std::fs::write(dir.join("src/c.rs"), [0xffu8, 0xfe, 0x00, 0xfd]).unwrap();

        let out = cmd_explore(&db, &dir, "target", None, 3, 80).unwrap();
        assert!(out.contains("let ok = 1;"), "readable file must still appear: {out}");
        let unavail_count = out.matches("(unavailable:").count();
        assert_eq!(unavail_count, 2, "expected 2 unavailable notices: {out}");

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn same_top_dir_homonym_stays_ambiguous() {
        let mut db = Database::open_in_memory().unwrap();
        let fake_agent = ExtractedFile {
            symbols: vec![ExtractedSymbol {
                parent_index: None,
                kind: SymbolKind::Method,
                name: "close".to_string(),
                qualified_name: "FakeAgent::close".to_string(),
                signature: "def close(self)".to_string(),
                doc: String::new(),
                start_line: 1,
                end_line: 2,
                is_declaration: false,
            }],
            edges: vec![],
            ..Default::default()
        };
        let journal = ExtractedFile {
            symbols: vec![ExtractedSymbol {
                parent_index: None,
                kind: SymbolKind::Method,
                name: "close".to_string(),
                qualified_name: "RunJournal::close".to_string(),
                signature: "def close(self)".to_string(),
                doc: String::new(),
                start_line: 1,
                end_line: 2,
                is_declaration: false,
            }],
            edges: vec![],
            ..Default::default()
        };
        let caller = ExtractedFile {
            symbols: vec![ExtractedSymbol {
                parent_index: None,
                kind: SymbolKind::Function,
                name: "test_run".to_string(),
                qualified_name: "test_run".to_string(),
                signature: "def test_run()".to_string(),
                doc: String::new(),
                start_line: 1,
                end_line: 3,
                is_declaration: false,
            }],
            edges: vec![ExtractedEdge {
                src_symbol_index: Some(0),
                dst_name: "close".to_string(),
                kind: EdgeKind::Calls,
                line: 2,
                receiver: None,
            }],
            ..Default::default()
        };

        db.replace_file_data("tests/test_fake.py", Language::Python, 1, 20, 2, &fake_agent)
            .unwrap();
        db.replace_file_data("core/journal.py", Language::Python, 1, 20, 2, &journal)
            .unwrap();
        db.replace_file_data("tests/test_other.py", Language::Python, 1, 20, 3, &caller)
            .unwrap();
        db.resolve_edges().unwrap();

        let fake_sym = resolve_target(&db, "tests/test_fake.py:FakeAgent::close").unwrap();
        let incoming = db.incoming_edges_for_symbol(&fake_sym).unwrap();
        assert_eq!(incoming.len(), 1);
        assert_eq!(
            incoming[0].confidence,
            crate::model::Confidence::Ambiguous,
            "same top_dir homonym must stay ambiguous"
        );

        let hs = cmd_hotspots(&db, None, HotspotSort::FanIn, 10).unwrap();
        for line in hs.lines().filter(|l| l.contains("FakeAgent::close")) {
            assert!(line.contains("in:0"), "expected in:0 for FakeAgent::close: {line}");
        }

        let journal_callers = cmd_callers(&db, "core/journal.py:RunJournal::close", 1, 10).unwrap();
        assert!(
            journal_callers.contains("tests/test_other.py"),
            "RunJournal::close callers must include tests/test_other.py: {journal_callers}"
        );
    }

    #[test]
    fn fifo_and_oversized_files_do_not_block_show_or_explore() {
        let dir = std::env::temp_dir().join(format!("cairn-fifo-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).unwrap();

        std::fs::write(dir.join("src/a.rs"), "fn target_ok() { let v = 1; }\n").unwrap();
        std::fs::write(dir.join("src/big.rs"), "fn target_big() { let v = 2; }\n").unwrap();
        #[cfg(unix)]
        std::fs::write(dir.join("src/fifo.rs"), "fn target_fifo() { let v = 3; }\n").unwrap();

        let mut db = Database::open_in_memory().unwrap();
        crate::scanner::scan_repo(&dir, &mut db, true).unwrap();

        // Replace src/big.rs with an oversized file (> MAX_FILE_BYTES).
        let big_data = vec![b'x'; (crate::scanner::MAX_FILE_BYTES + 1024) as usize];
        std::fs::write(dir.join("src/big.rs"), big_data).unwrap();
        assert!(cmd_show(&db, &dir, "target_big", 0).is_err());

        #[cfg(unix)]
        {
            let fifo_path = dir.join("src/fifo.rs");
            std::fs::remove_file(&fifo_path).unwrap();
            let status = std::process::Command::new("mkfifo")
                .arg(&fifo_path)
                .status()
                .expect("mkfifo should be available on unix");
            assert!(status.success());

            assert!(cmd_show(&db, &dir, "target_fifo", 0).is_err());

            let out = cmd_explore(&db, &dir, "target", None, 4, 80).unwrap();
            assert!(out.contains("let v = 1;"), "regular file must still appear: {out}");
            assert!(
                out.contains("(unavailable: not a regular file)"),
                "FIFO must be skipped without blocking: {out}"
            );
            assert!(
                out.contains("exceeds maximum size"),
                "oversized file must be reported unavailable: {out}"
            );
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn explore_truncates_giant_symbol_names_without_hiding_other_results() {
        let dir = std::env::temp_dir().join(format!("cairn-giant-name-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).unwrap();

        std::fs::write(dir.join("src/evil.rs"), "fn evil() { let e = 1; }\n").unwrap();
        std::fs::write(dir.join("src/good.rs"), "fn good_fn() { let ok = 42; }\n").unwrap();

        let mut db = Database::open_in_memory().unwrap();
        let giant_name = format!("match_{}", "Z".repeat(70_000));
        let evil = ExtractedFile {
            symbols: vec![ExtractedSymbol {
                parent_index: None,
                kind: SymbolKind::Function,
                name: "match_evil".to_string(),
                qualified_name: giant_name,
                signature: "fn match_evil()".to_string(),
                doc: String::new(),
                start_line: 1,
                end_line: 1,
                is_declaration: false,
            }],
            edges: vec![],
            ..Default::default()
        };
        let good = ExtractedFile {
            symbols: vec![ExtractedSymbol {
                parent_index: None,
                kind: SymbolKind::Function,
                name: "good_fn".to_string(),
                qualified_name: "match_good_fn".to_string(),
                signature: "fn good_fn()".to_string(),
                doc: String::new(),
                start_line: 1,
                end_line: 1,
                is_declaration: false,
            }],
            edges: vec![],
            ..Default::default()
        };
        db.replace_file_data("src/evil.rs", Language::Rust, 1, 20, 1, &evil)
            .unwrap();
        db.replace_file_data("src/good.rs", Language::Rust, 1, 20, 1, &good)
            .unwrap();

        let out = cmd_explore(&db, &dir, "match", None, 3, 60).unwrap();
        assert!(out.len() < 4096, "output too large: {} bytes", out.len());
        assert!(out.contains("chars)"), "expected truncated label: {out}");
        assert!(out.contains("good_fn"), "normal result must not be masked: {out}");
        assert!(out.contains("let ok = 42;"), "normal source must appear: {out}");

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn select_touched_symbols_picks_innermost_and_keeps_header_edits() {
        let make = |id: i64, kind: SymbolKind, name: &str, start: u32, end: u32| SymbolRecord {
            id,
            file_id: 1,
            file_path: "src/app.ts".to_string(),
            language: "typescript".to_string(),
            parent_id: None,
            kind,
            name: name.to_string(),
            qualified_name: name.to_string(),
            signature: String::new(),
            doc: String::new(),
            start_line: start,
            end_line: end,
            is_declaration: false,
        };
        let syms = vec![
            make(1, SymbolKind::Class, "Service", 1, 20),
            make(2, SymbolKind::Method, "Service::alpha", 3, 8),
            make(3, SymbolKind::Method, "Service::beta", 10, 18),
        ];

        // Inside `alpha` -> only `Service::alpha`.
        let inside = select_touched_symbols(&syms, &[(5, 6)]);
        assert_eq!(inside.iter().map(|s| s.id).collect::<Vec<_>>(), vec![2]);

        // Class header line -> only `Service`.
        let header = select_touched_symbols(&syms, &[(1, 2)]);
        assert_eq!(header.iter().map(|s| s.id).collect::<Vec<_>>(), vec![1]);

        // Spans header and `alpha` -> both `Service` and `Service::alpha`.
        let both = select_touched_symbols(&syms, &[(1, 5)]);
        assert_eq!(both.iter().map(|s| s.id).collect::<Vec<_>>(), vec![1, 2]);
    }

    #[test]
    fn cmd_diff_impact_end_to_end_on_real_git_repo() {
        use std::process::Command;

        let dir = std::env::temp_dir().join(format!("cairn-diff-impact-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("sub/src")).unwrap();

        let run = |args: &[&str]| {
            let st = Command::new("git")
                .arg("-C")
                .arg(&dir)
                .args(args)
                .status()
                .unwrap();
            assert!(st.success(), "git {args:?} failed");
        };

        run(&["init"]);
        std::fs::write(
            dir.join("sub/src/service.ts"),
            "export class Service {\n  alpha(x: number) {\n    return x + 1;\n  }\n  beta(x: number) {\n    return x * 2;\n  }\n}\n",
        )
        .unwrap();
        std::fs::write(
            dir.join("sub/src/caller.ts"),
            "import { Service } from './service';\nexport function useAlpha(s: Service) {\n  return s.alpha(1);\n}\nexport function useBeta(s: Service) {\n  return s.beta(2);\n}\n",
        )
        .unwrap();
        std::fs::write(
            dir.join("sub/src/entry.ts"),
            "import { useAlpha } from './caller';\nexport function main(s: any) {\n  return useAlpha(s);\n}\n",
        )
        .unwrap();
        run(&["add", "."]);
        run(&[
            "-c",
            "user.name=test",
            "-c",
            "user.email=test@example.com",
            "commit",
            "-m",
            "initial",
        ]);

        // Modify `Service::alpha` in working tree (unstaged) and `Service::beta` (staged).
        std::fs::write(
            dir.join("sub/src/service.ts"),
            "export class Service {\n  alpha(x: number) {\n    return x + 1;\n  }\n  beta(x: number) {\n    return x * 3;\n  }\n}\n",
        )
        .unwrap();
        run(&["add", "sub/src/service.ts"]);
        std::fs::write(
            dir.join("sub/src/service.ts"),
            "export class Service {\n  alpha(x: number) {\n    return x + 99;\n  }\n  beta(x: number) {\n    return x * 3;\n  }\n}\n",
        )
        .unwrap();

        let sub_repo = dir.join("sub");
        let mut db = Database::open_in_memory().unwrap();
        crate::scanner::scan_repo(&sub_repo, &mut db, false).unwrap();

        let staged_out = cmd_diff_impact(&db, &sub_repo, &DiffScope::Staged, 2, 40).unwrap();
        assert!(staged_out.contains("Service::beta"), "{staged_out}");
        assert!(!staged_out.contains("Service::alpha"), "{staged_out}");
        assert!(staged_out.contains("useBeta"), "{staged_out}");
        assert!(!staged_out.contains("useAlpha"), "{staged_out}");

        let wt_out = cmd_diff_impact(&db, &sub_repo, &DiffScope::WorkingTree, 2, 40).unwrap();
        assert!(wt_out.contains("Service::alpha"), "{wt_out}");
        assert!(wt_out.contains("Service::beta"), "{wt_out}");
        assert!(wt_out.contains("useAlpha"), "{wt_out}");
        assert!(wt_out.contains("main"), "{wt_out}");

        let base_out =
            cmd_diff_impact(&db, &sub_repo, &DiffScope::Base("HEAD".to_string()), 2, 40).unwrap();
        assert!(base_out.contains("Service::alpha"), "{base_out}");
        assert!(base_out.contains("Service::beta"), "{base_out}");

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn select_touched_symbols_handles_50k_symbols_linearly() {
        let mut syms = Vec::with_capacity(50_000);
        for i in 0..50_000u32 {
            let line = i + 1;
            syms.push(ExtractedSymbol {
                parent_index: None,
                kind: SymbolKind::Function,
                name: format!("f{i}"),
                qualified_name: format!("f{i}"),
                signature: String::new(),
                doc: String::new(),
                start_line: line,
                end_line: line,
                is_declaration: false,
            });
        }
        let start = std::time::Instant::now();
        let touched = select_touched_symbols_generic(&syms, &[(1, u32::MAX)]);
        let elapsed = start.elapsed();
        assert_eq!(touched.len(), 50_000);
        assert!(elapsed.as_secs() < 2, "selection too slow: {elapsed:?}");
    }

    #[test]
    fn cmd_diff_impact_detects_deleted_renamed_untracked_staged_drift_and_limit_truncation() {
        use std::process::Command;

        let dir = std::env::temp_dir().join(format!("cairn-diff-hard-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).unwrap();

        let run = |args: &[&str]| {
            let st = Command::new("git")
                .arg("-C")
                .arg(&dir)
                .args(args)
                .status()
                .unwrap();
            assert!(st.success(), "git {args:?} failed");
        };

        run(&["init"]);
        std::fs::write(
            dir.join("src/api.rs"),
            "pub fn removed_fn() -> u32 {\n    1\n}\npub fn kept_fn() -> u32 {\n    2\n}\npub fn staged_fn() -> u32 {\n    3\n}\n",
        )
        .unwrap();
        std::fs::write(
            dir.join("src/consumer.rs"),
            "pub fn c1() { crate::removed_fn(); }\npub fn c2() { staged_fn(); }\npub fn c3() { staged_fn(); }\n",
        )
        .unwrap();
        run(&["add", "."]);
        run(&[
            "-c",
            "user.name=test",
            "-c",
            "user.email=test@example.com",
            "commit",
            "-m",
            "init",
        ]);

        // Stage: delete `removed_fn`, modify `staged_fn`.
        std::fs::write(
            dir.join("src/api.rs"),
            "pub fn kept_fn() -> u32 {\n    2\n}\npub fn staged_fn() -> u32 {\n    30\n}\n",
        )
        .unwrap();
        run(&["add", "src/api.rs"]);

        // Unstaged: shift lines by +20 lines above `staged_fn` AND add an untracked file.
        let mut shifted = "// pad\n".repeat(20);
        shifted.push_str(
            "pub fn kept_fn() -> u32 {\n    2\n}\npub fn staged_fn() -> u32 {\n    30\n}\n",
        );
        std::fs::write(dir.join("src/api.rs"), shifted).unwrap();
        std::fs::write(dir.join("src/brand_new.rs"), "pub fn newly_added() {}\n").unwrap();

        let mut db = Database::open_in_memory().unwrap();
        crate::scanner::scan_repo(&dir, &mut db, false).unwrap();

        // `--staged` must still identify `removed_fn` (and its broken caller `c1`) and `staged_fn`,
        // NOT get shifted onto `kept_fn` by the 20 unstaged padding lines!
        let staged = cmd_diff_impact(&db, &dir, &DiffScope::Staged, 2, 40).unwrap();
        assert!(staged.contains("Removed/renamed symbols"), "{staged}");
        assert!(staged.contains("removed_fn"), "{staged}");
        assert!(staged.contains("c1"), "expected broken caller c1: {staged}");
        assert!(staged.contains("staged_fn"), "{staged}");
        assert!(!staged.contains("newly_added"), "{staged}");

        // `WorkingTree` must include untracked `src/brand_new.rs` (`newly_added`).
        let wt = cmd_diff_impact(&db, &dir, &DiffScope::WorkingTree, 2, 40).unwrap();
        assert!(wt.contains("newly_added"), "expected untracked file symbol: {wt}");

        // `--limit 1` must explicitly report truncation.
        let limited = cmd_diff_impact(&db, &dir, &DiffScope::WorkingTree, 2, 1).unwrap();
        assert!(
            limited.contains("truncated at limit=1"),
            "expected explicit truncation notice: {limited}"
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn cmd_diff_impact_reports_overloads_homonyms_and_unanalyzed_files() {
        use std::process::Command;

        let dir = std::env::temp_dir().join(format!("cairn-diff-scope-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).unwrap();
        let run = |args: &[&str]| {
            let st = Command::new("git").arg("-C").arg(&dir).args(args).status().unwrap();
            assert!(st.success(), "git {args:?} failed");
        };
        let write = |path: &str, text: &str| std::fs::write(dir.join(path), text).unwrap();
        let conv = |body: &str| {
            format!(
                "pub struct E;\nimpl From<u8> for E {{\n    fn from(_: u8) -> E {{\n        E\n    }}\n}}\n\
                 impl From<u16> for E {{\n    fn from(_: u16) -> E {{\n        {body}\n    }}\n}}\n"
            )
        };

        run(&["init", "-q"]);
        write("src/conv.rs", &conv("E"));
        write("src/a.py", "def helper():\n    return 1\n\ndef other():\n    return 0\n");
        write("src/c.py", "def helper():\n    return 3\n");
        write("src/b.py", "from a import helper\ndef user():\n    return helper()\n");
        write("src/ignored.py", "def ignored():\n    return 1\n");
        write("src/big.py", "def big():\n    return 1\n");
        run(&["add", "."]);
        run(&["-c", "user.name=t", "-c", "user.email=t@example.com", "commit", "-qm", "init"]);

        // Second `E::from` edited, `helper` removed from a.py while c.py keeps a homonym,
        // a tracked file hidden by .gitignore, and one that outgrew the size limit.
        write("src/conv.rs", &conv("{ E }"));
        write("src/a.py", "def other():\n    return 0\n");
        write("src/ignored.py", "def ignored():\n    return 2\n");
        write(".gitignore", "src/ignored.py\n");
        write("src/big.py", &"# padding\n".repeat(250_000));
        run(&["add", "src/conv.rs"]);

        let mut db = Database::open_in_memory().unwrap();
        crate::scanner::scan_repo(&dir, &mut db, false).unwrap();

        let staged = cmd_diff_impact(&db, &dir, &DiffScope::Staged, 1, 40).unwrap();
        assert!(staged.contains("src/conv.rs:L8-L10 | E::from"), "{staged}");
        assert!(!staged.contains("src/conv.rs:L3-L5"), "{staged}");

        let wt = cmd_diff_impact(&db, &dir, &DiffScope::WorkingTree, 1, 40).unwrap();
        assert!(
            wt.contains("L3 user -> helper [removed] (d=1, possible: now linked to helper in src/c.py)"),
            "{wt}"
        );
        assert!(wt.contains("Changed files not analyzed (2;"), "{wt}");
        assert!(wt.contains("  src/big.py\n") && wt.contains("  src/ignored.py\n"), "{wt}");
        // An unreadable new version says nothing about which functions are gone.
        assert!(!wt.contains("| big"), "{wt}");

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn symbol_matcher_prefers_signature_then_position() {
        let indexed = |id: i64, signature: &str| SymbolRecord {
            id,
            file_id: 1,
            file_path: "src/e.rs".to_string(),
            language: "rust".to_string(),
            parent_id: None,
            kind: SymbolKind::Method,
            name: "from".to_string(),
            qualified_name: "E::from".to_string(),
            signature: signature.to_string(),
            doc: String::new(),
            start_line: id as u32 * 10,
            end_line: id as u32 * 10 + 2,
            is_declaration: false,
        };
        let extracted = |signature: &str| ExtractedSymbol {
            parent_index: None,
            kind: SymbolKind::Method,
            name: "from".to_string(),
            qualified_name: "E::from".to_string(),
            signature: signature.to_string(),
            doc: String::new(),
            start_line: 1,
            end_line: 2,
            is_declaration: false,
        };
        // An overload was added first since that revision, which shifts every position.
        let current = [indexed(1, "from(u32)"), indexed(2, "from(u8)"), indexed(3, "from(u16)")];
        let matcher = SymbolMatcher::new(&current);
        let ids = |revision: &[ExtractedSymbol], touched: &[bool]| {
            matcher.find_touched(revision, touched).iter().map(|r| r.id).collect::<Vec<_>>()
        };
        let revision = [extracted("from(u8)"), extracted("from(u16)")];
        assert_eq!(ids(&revision, &[false, true]), vec![3]);
        assert_eq!(ids(&revision, &[true, false]), vec![2]);
        // Changed signature: fall back to the position.
        let renamed = [extracted("from(u32)"), extracted("from(x: u8)")];
        assert_eq!(ids(&renamed, &[false, true]), vec![2]);
    }
}
