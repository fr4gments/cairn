use std::collections::HashSet;
use std::path::Path;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use anyhow::Result;
use ignore::WalkBuilder;

use crate::db::Database;
use crate::extract::extract_file;
use crate::model::{Language, ScanReport};

pub fn scan_repo(repo_root: &Path, db: &mut Database, force: bool) -> Result<ScanReport> {
    let start = Instant::now();
    let root = repo_root
        .canonicalize()
        .unwrap_or_else(|_| repo_root.to_path_buf());

    let existing = db.get_all_files()?;
    let mut seen: HashSet<String> = HashSet::new();
    let mut files_scanned = 0usize;
    let mut files_reindexed = 0usize;

    let walker = WalkBuilder::new(&root)
        .hidden(true)
        .git_ignore(true)
        .git_exclude(true)
        .build();

    for entry in walker.flatten() {
        let path = entry.path();
        if !entry.file_type().is_some_and(|ft| ft.is_file()) {
            continue;
        }

        let Some(ext) = path.extension().and_then(|e| e.to_str()) else {
            continue;
        };
        let Some(lang) = Language::from_extension(ext) else {
            continue;
        };

        let rel = match path.strip_prefix(&root) {
            Ok(r) => r,
            Err(_) => continue,
        };
        let rel_str = rel
            .components()
            .map(|c| c.as_os_str().to_string_lossy())
            .collect::<Vec<_>>()
            .join("/");

        if is_skipped_path(&rel_str) {
            continue;
        }

        files_scanned += 1;
        seen.insert(rel_str.clone());

        let Ok(meta) = std::fs::metadata(path) else {
            continue;
        };
        let size_bytes = meta.len() as i64;
        let mtime_ns = meta
            .modified()
            .ok()
            .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
            .map(|d| d.as_nanos().min(i64::MAX as u128) as i64)
            .unwrap_or(0);

        if !force
            && let Some(prev) = existing.get(&rel_str)
            && prev.mtime_ns == mtime_ns
            && prev.size_bytes == size_bytes
        {
            continue;
        }

        let Ok(source) = std::fs::read_to_string(path) else {
            continue;
        };
        let line_count = source.lines().count() as u32;
        let extracted = match extract_file(lang, &source) {
            Ok(ex) => ex,
            Err(err) => {
                eprintln!("cairn: warning: failed to parse {rel_str}: {err}");
                continue;
            }
        };

        db.replace_file_data(&rel_str, lang, mtime_ns, size_bytes, line_count, &extracted)?;
        files_reindexed += 1;
    }

    let mut files_removed = 0usize;
    for old_path in existing.keys() {
        if !seen.contains(old_path) {
            db.remove_file(old_path)?;
            files_removed += 1;
        }
    }

    if files_reindexed > 0 || files_removed > 0 {
        db.resolve_edges()?;
        let now_unix = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_secs())
            .unwrap_or(0);
        db.set_meta("last_scan_unix", &now_unix.to_string())?;
        db.set_meta("repo_root", &root.display().to_string())?;
    }

    let (total_files, total_symbols, total_edges) = db.totals()?;
    Ok(ScanReport {
        files_scanned,
        files_reindexed,
        files_removed,
        total_files,
        total_symbols,
        total_edges,
        elapsed_ms: start.elapsed().as_millis(),
    })
}

fn is_skipped_path(rel_path: &str) -> bool {
    const SKIP_DIRS: &[&str] = &[
        ".cairn",
        "target",
        "__pycache__",
        ".venv",
        "venv",
        ".mypy_cache",
        ".pytest_cache",
    ];
    rel_path.split('/').any(|seg| SKIP_DIRS.contains(&seg))
}

#[cfg(test)]
mod tests {
    use super::is_skipped_path;

    #[test]
    fn skipped_paths() {
        assert!(is_skipped_path(".cairn/index.db"));
        assert!(is_skipped_path("sub/.cairn/index.db"));
        assert!(is_skipped_path("target/debug/cairn"));
        assert!(is_skipped_path("crates/a/target/release/lib.rs"));
        assert!(is_skipped_path("pkg/__pycache__/mod.py"));
        assert!(is_skipped_path(".venv/lib/python3.12/site.py"));
        assert!(is_skipped_path("app/venv/bin/activate.py"));
        assert!(is_skipped_path(".pytest_cache/v/cache.py"));
        assert!(!is_skipped_path("src/main.rs"));
        assert!(!is_skipped_path("shaders/peint.wgsl"));
        assert!(!is_skipped_path("scripts/train.py"));
    }
}
