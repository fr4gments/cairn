use std::collections::HashSet;
use std::path::Path;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use anyhow::Result;
use ignore::WalkBuilder;

use crate::db::{Database, PendingFileUpdate};
use crate::extract::extract_file_for_path;
use crate::model::{ExtractedFile, Language, ScanReport};
use crate::packages::{Package, is_manifest, read_manifest};

/// Maximum source file size parsed by tree-sitter (2 MiB).
pub const MAX_FILE_BYTES: u64 = 2 * 1024 * 1024;

pub fn scan_repo(repo_root: &Path, db: &mut Database, force: bool) -> Result<ScanReport> {
    let start = Instant::now();
    let root = repo_root
        .canonicalize()
        .unwrap_or_else(|_| repo_root.to_path_buf());

    db.check_schema()?;
    let existing = db.get_all_files()?;
    let mut seen: HashSet<String> = HashSet::new();
    let mut updates: Vec<PendingFileUpdate> = Vec::new();
    let mut packages: Vec<Package> = Vec::new();
    let mut files_scanned = 0usize;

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

        let file_name = path.file_name().and_then(|name| name.to_str()).unwrap_or("");
        let lang = path.extension().and_then(|e| e.to_str()).and_then(Language::from_extension);
        if lang.is_none() && !is_manifest(file_name) {
            continue;
        }

        let rel = match path.strip_prefix(&root) {
            Ok(r) => r,
            Err(_) => continue,
        };
        let rel_str = rel
            .components()
            .map(|c| c.as_os_str().to_string_lossy())
            .collect::<Vec<_>>()
            .join("/");

        if is_skipped_path(&root, &rel_str) {
            continue;
        }

        let Some(lang) = lang else {
            if let Ok(text) = std::fs::read_to_string(path) {
                let dir = rel_str.rsplit_once('/').map_or("", |(dir, _)| dir);
                packages.extend(read_manifest(dir, file_name, &text));
            }
            continue;
        };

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

        // Parse outside the write transaction; record empty metadata on oversized,
        // non-UTF-8, or unparseable files so stale symbols are cleared and we don't
        // retry them on every query.
        let (line_count, extracted) = if meta.len() > MAX_FILE_BYTES {
            eprintln!("cairn: warning: skipping oversized file ({} bytes): {rel_str}", meta.len());
            (0, ExtractedFile::default())
        } else {
            match std::fs::read_to_string(path) {
                Ok(source) => {
                    let lc = source.lines().count() as u32;
                    match extract_file_for_path(lang, path, &source) {
                        Ok(ex) => (lc, ex),
                        Err(err) => {
                            eprintln!("cairn: warning: failed to parse {rel_str}: {err}");
                            (0, ExtractedFile::default())
                        }
                    }
                }
                Err(_) => {
                    eprintln!("cairn: warning: skipping unreadable/non-UTF-8 file: {rel_str}");
                    (0, ExtractedFile::default())
                }
            }
        };

        updates.push(PendingFileUpdate {
            path: rel_str,
            lang,
            mtime_ns,
            size_bytes,
            line_count,
            extracted,
        });
    }

    let removed: Vec<String> = existing
        .keys()
        .filter(|old_path| !seen.contains(*old_path))
        .cloned()
        .collect();

    let files_reindexed = updates.len();
    let files_removed = removed.len();

    packages.sort();
    packages.dedup();
    let packages = (packages != db.packages()?).then_some(packages);

    if files_reindexed > 0 || files_removed > 0 || packages.is_some() {
        let now_unix = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_secs())
            .unwrap_or(0);
        let root = root.display().to_string();
        db.apply_scan(&updates, &removed, packages.as_deref(), &root, now_unix)?;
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

pub(crate) fn is_skipped_path(repo_root: &Path, rel_path: &str) -> bool {
    const ALWAYS_SKIP: &[&str] = &[
        ".cairn",
        "__pycache__",
        ".venv",
        "venv",
        ".mypy_cache",
        ".pytest_cache",
        "CMakeFiles",
        "node_modules",
        ".next",
        ".nuxt",
        ".svelte-kit",
        ".turbo",
        ".parcel-cache",
        ".zig-cache",
        "zig-cache",
        "zig-out",
    ];
    let segments: Vec<&str> = rel_path.split('/').collect();
    if let Some(last) = segments.last() {
        let lower = last.to_ascii_lowercase();
        if lower.ends_with(".min.js")
            || lower.ends_with(".min.mjs")
            || lower.ends_with(".min.cjs")
            || lower.ends_with(".bundle.js")
        {
            return true;
        }
    }
    for (idx, seg) in segments.iter().enumerate() {
        if ALWAYS_SKIP.contains(seg) || seg.starts_with("cmake-build-") {
            return true;
        }
        if *seg == "target" {
            // Skip Cargo build directories (repo root `target/` or sibling to a `Cargo.toml`),
            // but keep legitimate source modules like `src/target/mod.rs`.
            if idx == 0 {
                return true;
            }
            let parent = segments[..idx].join("/");
            if repo_root.join(parent).join("Cargo.toml").is_file() {
                return true;
            }
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn skipped_paths() {
        let dir = std::env::temp_dir().join(format!("cairn-scan-skip-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("crates/a")).unwrap();
        std::fs::write(dir.join("crates/a/Cargo.toml"), "[package]\nname='a'\n").unwrap();

        assert!(is_skipped_path(&dir, ".cairn/index.db"));
        assert!(is_skipped_path(&dir, "sub/.cairn/index.db"));
        assert!(is_skipped_path(&dir, "target/debug/cairn"));
        assert!(is_skipped_path(&dir, "crates/a/target/release/lib.rs"));
        assert!(is_skipped_path(&dir, "pkg/__pycache__/mod.py"));
        assert!(is_skipped_path(&dir, ".venv/lib/python3.12/site.py"));
        assert!(is_skipped_path(&dir, "app/venv/bin/activate.py"));
        assert!(is_skipped_path(&dir, ".pytest_cache/v/cache.py"));
        assert!(is_skipped_path(&dir, "node_modules/pkg/index.js"));
        assert!(is_skipped_path(&dir, ".next/server/app.js"));
        assert!(is_skipped_path(&dir, "static/app.min.js"));
        assert!(is_skipped_path(&dir, "dist/app.bundle.js"));
        assert!(!is_skipped_path(&dir, "src/target/mod.rs"));
        assert!(!is_skipped_path(&dir, "src/coverage/mod.rs"));
        assert!(!is_skipped_path(&dir, "src/main.rs"));
        assert!(!is_skipped_path(&dir, "shaders/peint.wgsl"));
        assert!(!is_skipped_path(&dir, "scripts/train.py"));
        assert!(!is_skipped_path(&dir, "src/app.ts"));
        assert!(!is_skipped_path(&dir, "src/Button.tsx"));
        assert!(!is_skipped_path(&dir, "lib/util.mjs"));
        assert!(is_skipped_path(&dir, "zig-cache/o/abc/foo.zig"));
        assert!(is_skipped_path(&dir, "zig-out/bin/app.zig"));
        assert!(!is_skipped_path(&dir, "src/chunk.zig"));
        assert!(!is_skipped_path(&dir, "shaders/voxel.frag"));

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn non_utf8_file_clears_stale_symbols_and_caches_mtime() {
        let dir = std::env::temp_dir().join(format!("cairn-scan-utf8-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let file_path = dir.join("sample.rs");
        std::fs::write(&file_path, "fn old_fn() {}\n").unwrap();

        let mut db = Database::open_in_memory().unwrap();
        let r1 = scan_repo(&dir, &mut db, false).unwrap();
        assert_eq!(r1.files_reindexed, 1);
        assert_eq!(r1.total_symbols, 1);

        // Overwrite with invalid UTF-8 bytes and ensure size changes.
        std::fs::write(&file_path, b"\xff\xfe\xfd\x00invalid_utf8_bytes").unwrap();
        let r2 = scan_repo(&dir, &mut db, false).unwrap();
        assert_eq!(r2.files_reindexed, 1);
        assert_eq!(r2.total_symbols, 0);

        // Next warm scan must NOT re-attempt the failed file.
        let r3 = scan_repo(&dir, &mut db, false).unwrap();
        assert_eq!(r3.files_reindexed, 0);

        let _ = std::fs::remove_dir_all(&dir);
    }
}
