use std::path::{Component, Path, PathBuf};

use anyhow::{Context, Result, bail};
use serde_json::{Map, Value, json};

pub struct McpConfigOptions<'a> {
    pub repo: Option<&'a Path>,
    pub db: Option<&'a Path>,
    pub no_refresh: bool,
    pub global: bool,
    pub server_name: &'a str,
    pub bin_override: Option<&'a str>,
}

/// Render an `mcpServers` JSON snippet for launching `cairn mcp`.
///
/// Validates inputs and resolves absolute paths without creating or opening any
/// database file or cache directory.
pub fn render_mcp_config(opts: &McpConfigOptions<'_>) -> Result<String> {
    let server_name = opts.server_name.trim();
    if server_name.is_empty() {
        bail!("MCP server name must not be empty");
    }
    if server_name.chars().any(crate::query::is_unsafe_char) {
        bail!("MCP server name must not contain control or bidi format characters");
    }

    if opts.global && opts.db.is_some() {
        bail!("--global cannot be combined with --db");
    }
    if opts.global && opts.repo.is_some() {
        bail!("--global cannot be combined with --repo");
    }

    let command = match opts.bin_override {
        Some(raw) => {
            if raw.trim().is_empty() {
                bail!("Binary override must not be empty");
            }
            if raw.chars().any(crate::query::is_unsafe_char) {
                bail!("Binary override must not contain control or bidi format characters");
            }
            raw.to_string()
        }
        None => match std::env::current_exe() {
            Ok(exe) => clean_canonical_utf8(&exe, "Executable")?,
            Err(_) => "cairn".to_string(),
        },
    };

    let mut args = Vec::new();
    if !opts.global {
        let repo = opts.repo.unwrap_or_else(|| Path::new("."));
        if repo.as_os_str().is_empty() || !repo.is_dir() {
            bail!(
                "Repository path does not exist or is not a directory: {}",
                repo.display()
            );
        }
        let canonical_repo = repo.canonicalize().with_context(|| {
            format!("Failed to canonicalize repository path: {}", repo.display())
        })?;
        let abs_repo = clean_canonical_utf8(&canonical_repo, "Repository")?;
        args.push(Value::String("--repo".to_string()));
        args.push(Value::String(abs_repo));

        if let Some(db_path) = opts.db {
            let abs_db = resolve_db_path(db_path)?;
            args.push(Value::String("--db".to_string()));
            args.push(Value::String(abs_db));
        }
    }
    if opts.no_refresh {
        args.push(Value::String("--no-refresh".to_string()));
    }
    args.push(Value::String("mcp".to_string()));

    let mut servers = Map::new();
    servers.insert(
        server_name.to_string(),
        json!({
            "command": command,
            "args": args,
        }),
    );

    let root = json!({
        "mcpServers": servers,
    });

    serde_json::to_string_pretty(&root).context("Failed to serialize MCP config JSON")
}

/// Strip Windows extended-length verbatim path prefixes (`\\?\` and `\\?\UNC\`).
pub fn clean_verbatim_prefix(s: &str) -> String {
    if let Some(rest) = s.strip_prefix(r"\\?\UNC\") {
        format!(r"\\{rest}")
    } else if let Some(rest) = s.strip_prefix(r"\\?\") {
        rest.to_string()
    } else {
        s.to_string()
    }
}

fn clean_canonical_utf8(path: &Path, what: &str) -> Result<String> {
    let s = path.to_str().ok_or_else(|| {
        anyhow::anyhow!(
            "{what} path is not valid UTF-8 and cannot be represented in MCP JSON: {}",
            path.display()
        )
    })?;
    Ok(clean_verbatim_prefix(s))
}

fn resolve_db_path(db_path: &Path) -> Result<String> {
    if db_path.as_os_str().is_empty() {
        bail!("Database path must not be empty");
    }
    if is_symlink(db_path) {
        bail!("Database path must not be a symlink: {}", db_path.display());
    }
    if db_path.is_dir() {
        bail!(
            "Database path must be a file, not a directory: {}",
            db_path.display()
        );
    }
    let file_name = db_path.file_name().ok_or_else(|| {
        anyhow::anyhow!(
            "Database path must have a valid file name: {}",
            db_path.display()
        )
    })?;
    let joined = if db_path.is_absolute() {
        db_path.to_path_buf()
    } else {
        std::env::current_dir()
            .context("Failed to determine current working directory")?
            .join(db_path)
    };

    // Match OS kernel & `Database::open` semantics: do NOT lexically collapse `..`
    // before resolving an existing symlinked parent segment (`lien/../x.db`).
    let parent = joined.parent().filter(|p| !p.as_os_str().is_empty());
    let resolved = if let Some(p) = parent {
        match std::fs::symlink_metadata(p) {
            Ok(meta) => {
                if meta.file_type().is_symlink() {
                    bail!(
                        "Database parent directory must not be a symlink: {}",
                        p.display()
                    );
                }
                if !meta.is_dir() {
                    bail!("Database parent path is not a directory: {}", p.display());
                }
                let canon_parent = p.canonicalize().with_context(|| {
                    format!("Failed to canonicalize database parent: {}", p.display())
                })?;
                canon_parent.join(file_name)
            }
            Err(_) => resolve_missing_parent(p)?.join(file_name),
        }
    } else {
        joined.clone()
    };

    if is_symlink(&resolved) {
        bail!(
            "Resolved database path must not be a symlink: {}",
            resolved.display()
        );
    }
    if resolved.is_dir() {
        bail!(
            "Database path must be a file, not a directory: {}",
            resolved.display()
        );
    }

    clean_canonical_utf8(&resolved, "Database")
}

/// Walk parent components left-to-right, resolving existing ancestors via the OS
/// (matching `..` after symlinks) and lexically tracking missing trailing segments.
fn resolve_missing_parent(dir: &Path) -> Result<PathBuf> {
    let mut acc = PathBuf::new();
    let mut missing_depth = 0usize;
    for comp in dir.components() {
        match comp {
            Component::Prefix(_) | Component::RootDir => acc.push(comp),
            Component::CurDir => {}
            Component::Normal(seg) => {
                if missing_depth == 0 {
                    let next = acc.join(seg);
                    match std::fs::symlink_metadata(&next) {
                        Ok(_) => {
                            if !next.is_dir() {
                                bail!(
                                    "Database ancestor path is not a directory: {}",
                                    next.display()
                                );
                            }
                            acc = next.canonicalize().with_context(|| {
                                format!(
                                    "Failed to canonicalize database ancestor: {}",
                                    next.display()
                                )
                            })?;
                        }
                        Err(_) => {
                            acc = next;
                            missing_depth = 1;
                        }
                    }
                } else {
                    acc.push(seg);
                    missing_depth += 1;
                }
            }
            Component::ParentDir => {
                if missing_depth > 0 {
                    acc.pop();
                    missing_depth -= 1;
                } else {
                    let next = acc.join("..");
                    acc = next.canonicalize().unwrap_or(next);
                }
            }
        }
    }
    Ok(acc)
}

fn is_symlink(path: &Path) -> bool {
    std::fs::symlink_metadata(path).is_ok_and(|m| m.file_type().is_symlink())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::time::{SystemTime, UNIX_EPOCH};

    static COUNTER: AtomicU64 = AtomicU64::new(0);

    struct TestDir {
        path: PathBuf,
    }

    impl TestDir {
        fn new(label: &str) -> Self {
            let id = COUNTER.fetch_add(1, Ordering::Relaxed);
            let nanos = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap_or_default()
                .as_nanos();
            let path = std::env::temp_dir().join(format!(
                "cairn_mcp_cfg_test_{}_{}_{}_{}",
                label,
                std::process::id(),
                nanos,
                id
            ));
            std::fs::create_dir_all(&path).unwrap();
            Self { path }
        }

        fn path(&self) -> &Path {
            &self.path
        }
    }

    impl Drop for TestDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.path);
        }
    }

    fn base_opts<'a>(repo: &'a Path) -> McpConfigOptions<'a> {
        McpConfigOptions {
            repo: Some(repo),
            db: None,
            no_refresh: false,
            global: false,
            server_name: "cairn",
            bin_override: None,
        }
    }

    #[test]
    fn clean_verbatim_prefix_handles_windows_and_unix_paths() {
        assert_eq!(
            clean_verbatim_prefix(r"\\?\C:\Users\me\repo"),
            r"C:\Users\me\repo"
        );
        assert_eq!(
            clean_verbatim_prefix(r"\\?\UNC\server\share\repo"),
            r"\\server\share\repo"
        );
        assert_eq!(clean_verbatim_prefix("/home/me/repo"), "/home/me/repo");
    }

    #[test]
    fn special_chars_round_trip_cleanly() {
        let dir = TestDir::new("special");
        #[cfg(unix)]
        let repo = dir.path().join("my \"quoted\" \\dir café");
        #[cfg(not(unix))]
        let repo = dir.path().join("my spaced dir café");
        std::fs::create_dir_all(&repo).unwrap();

        let opts = McpConfigOptions {
            repo: Some(&repo),
            db: None,
            no_refresh: false,
            global: false,
            server_name: "cairn",
            bin_override: Some(r#"C:\Program Files\cairn "bin"\cairn.exe"#),
        };

        let rendered = render_mcp_config(&opts).unwrap();
        let parsed: Value = serde_json::from_str(&rendered).unwrap();
        let server = &parsed["mcpServers"]["cairn"];
        assert_eq!(
            server["command"].as_str().unwrap(),
            r#"C:\Program Files\cairn "bin"\cairn.exe"#
        );
        let expected_repo = clean_canonical_utf8(&repo.canonicalize().unwrap(), "Repository").unwrap();
        assert_eq!(
            server["args"].as_array().unwrap(),
            &[json!("--repo"), json!(expected_repo), json!("mcp")]
        );
    }

    #[test]
    fn relative_db_normalizes_without_creating_file() {
        let dir = TestDir::new("rel_db");
        let rel_db = Path::new("./nonexistent_sub/../cairn_should_not_exist.db");
        let expected_db = clean_canonical_utf8(
            &std::env::current_dir()
                .unwrap()
                .canonicalize()
                .unwrap()
                .join("cairn_should_not_exist.db"),
            "Database",
        )
        .unwrap();

        let opts = McpConfigOptions {
            repo: Some(dir.path()),
            db: Some(rel_db),
            no_refresh: false,
            global: false,
            server_name: "cairn",
            bin_override: None,
        };

        let rendered = render_mcp_config(&opts).unwrap();
        assert!(!Path::new(&expected_db).exists());

        let parsed: Value = serde_json::from_str(&rendered).unwrap();
        let args = parsed["mcpServers"]["cairn"]["args"].as_array().unwrap();
        assert_eq!(args.len(), 5);
        assert_eq!(args[2], json!("--db"));
        assert_eq!(args[3], json!(expected_db));
        assert!(Path::new(args[3].as_str().unwrap()).is_absolute());
        assert_eq!(args[4], json!("mcp"));
    }

    #[test]
    fn rejects_invalid_db_paths() {
        let dir = TestDir::new("bad_db");
        for bad in [Path::new(""), Path::new("."), Path::new(".."), Path::new("/")] {
            let mut opts = base_opts(dir.path());
            opts.db = Some(bad);
            assert!(
                render_mcp_config(&opts).is_err(),
                "expected error for db={bad:?}"
            );
        }
    }

    #[cfg(unix)]
    #[test]
    fn rejects_symlink_db() {
        let dir = TestDir::new("symlink_db");
        let real_db = dir.path().join("real.db");
        std::fs::write(&real_db, b"").unwrap();
        let link_db = dir.path().join("link.db");
        std::os::unix::fs::symlink(&real_db, &link_db).unwrap();

        let mut opts = base_opts(dir.path());
        opts.db = Some(&link_db);
        let err = render_mcp_config(&opts).unwrap_err();
        assert!(err.to_string().contains("symlink"), "got: {err}");

        // Dangling symlink must also be rejected.
        let dangling = dir.path().join("dangling.db");
        std::os::unix::fs::symlink(dir.path().join("missing.db"), &dangling).unwrap();
        opts.db = Some(&dangling);
        let err = render_mcp_config(&opts).unwrap_err();
        assert!(err.to_string().contains("symlink"), "got: {err}");
    }

    #[test]
    fn server_name_validation_and_custom_name() {
        let dir = TestDir::new("name");

        let mut opts = base_opts(dir.path());
        opts.server_name = "  my-cairn  ";
        let rendered = render_mcp_config(&opts).unwrap();
        let parsed: Value = serde_json::from_str(&rendered).unwrap();
        assert!(parsed["mcpServers"]["my-cairn"].is_object());

        for bad in ["", "   ", "bad\nname", "bad\0name", "bad\tname"] {
            opts.server_name = bad;
            assert!(
                render_mcp_config(&opts).is_err(),
                "expected error for server_name={bad:?}"
            );
        }
    }

    #[test]
    fn bin_override_and_validation() {
        let dir = TestDir::new("bin");

        let mut opts = base_opts(dir.path());
        opts.bin_override = Some("/opt/bin/cairn");
        let rendered = render_mcp_config(&opts).unwrap();
        let parsed: Value = serde_json::from_str(&rendered).unwrap();
        assert_eq!(
            parsed["mcpServers"]["cairn"]["command"].as_str().unwrap(),
            "/opt/bin/cairn"
        );

        for bad in ["", "   ", "cairn\n", "cairn\x1b"] {
            opts.bin_override = Some(bad);
            assert!(
                render_mcp_config(&opts).is_err(),
                "expected error for bin_override={bad:?}"
            );
        }
    }

    #[test]
    fn no_refresh_appears_before_mcp() {
        let dir = TestDir::new("no_refresh");
        let mut opts = base_opts(dir.path());
        opts.no_refresh = true;
        let rendered = render_mcp_config(&opts).unwrap();
        let parsed: Value = serde_json::from_str(&rendered).unwrap();
        let args = parsed["mcpServers"]["cairn"]["args"].as_array().unwrap();
        assert_eq!(args.len(), 4);
        assert_eq!(args[2], json!("--no-refresh"));
        assert_eq!(args[3], json!("mcp"));
    }

    #[test]
    fn rejects_nonexistent_repo() {
        let dir = TestDir::new("missing_repo");
        let missing = dir.path().join("does-not-exist");
        let opts = base_opts(&missing);
        assert!(render_mcp_config(&opts).is_err());

        let file_path = dir.path().join("not_a_dir.txt");
        std::fs::write(&file_path, b"hi").unwrap();
        let opts = base_opts(&file_path);
        assert!(render_mcp_config(&opts).is_err());
    }

    #[test]
    fn rejects_directory_db_and_bidi_override_chars() {
        let dir = TestDir::new("dir_db_bidi");

        let mut opts = base_opts(dir.path());
        opts.db = Some(dir.path());
        assert!(
            render_mcp_config(&opts).is_err(),
            "existing directory must be rejected as --db"
        );

        opts.db = None;
        opts.server_name = "cairn\u{202e}fake";
        assert!(
            render_mcp_config(&opts).is_err(),
            "bidi override must be rejected in server_name"
        );

        opts.server_name = "cairn";
        opts.bin_override = Some("/usr/bin/cairn\u{202e}");
        assert!(
            render_mcp_config(&opts).is_err(),
            "bidi override must be rejected in bin_override"
        );
    }

    #[cfg(unix)]
    #[test]
    fn canonicalizes_deepest_existing_symlink_ancestor_for_missing_db_subdir() {
        let dir = TestDir::new("sym_ancestor_missing");
        let real_dir = dir.path().join("real");
        std::fs::create_dir_all(&real_dir).unwrap();
        let link_dir = dir.path().join("link");
        std::os::unix::fs::symlink(&real_dir, &link_dir).unwrap();

        let db_path = link_dir.join("newsub").join("index.db");
        let mut opts = base_opts(dir.path());
        opts.db = Some(&db_path);
        let rendered = render_mcp_config(&opts).unwrap();
        let parsed: Value = serde_json::from_str(&rendered).unwrap();
        let got = parsed["mcpServers"]["cairn"]["args"][3].as_str().unwrap();
        let expected = real_dir
            .canonicalize()
            .unwrap()
            .join("newsub")
            .join("index.db");
        assert_eq!(got, clean_canonical_utf8(&expected, "Database").unwrap());
        assert!(!real_dir.join("newsub").exists());
    }

    #[cfg(unix)]
    #[test]
    fn db_symlink_dotdot_matches_kernel_and_leaf_symlink_parent_is_rejected() {
        let dir = TestDir::new("sym_dotdot");
        let a_dir = dir.path().join("a");
        let b_target = dir.path().join("b").join("target");
        std::fs::create_dir_all(&a_dir).unwrap();
        std::fs::create_dir_all(&b_target).unwrap();
        let link = a_dir.join("lien");
        std::os::unix::fs::symlink(&b_target, &link).unwrap();

        // `a/lien/../x.db` follows `lien` -> `b/target`, then `..` -> `b/x.db`.
        let dotdot_db = link.join("..").join("x.db");
        let mut opts = base_opts(dir.path());
        opts.db = Some(&dotdot_db);
        let rendered = render_mcp_config(&opts).unwrap();
        let parsed: Value = serde_json::from_str(&rendered).unwrap();
        let got = parsed["mcpServers"]["cairn"]["args"][3].as_str().unwrap();
        let expected = dir.path().join("b").canonicalize().unwrap().join("x.db");
        assert_eq!(got, clean_canonical_utf8(&expected, "Database").unwrap());

        // Leaf parent directory being a symlink must be rejected to match `Database::open`.
        let leaf_sym_db = link.join("x.db");
        opts.db = Some(&leaf_sym_db);
        let err = render_mcp_config(&opts).unwrap_err();
        assert!(err.to_string().contains("symlink"), "got: {err}");
    }

    // macOS (APFS) refuses to create non-UTF-8 file names.
    #[cfg(target_os = "linux")]
    #[test]
    fn rejects_non_utf8_repo_path() {
        use std::ffi::OsStr;
        use std::os::unix::ffi::OsStrExt;

        let dir = TestDir::new("non_utf8_repo");
        let bad_repo = dir.path().join(OsStr::from_bytes(b"bad_\xff_repo"));
        std::fs::create_dir_all(&bad_repo).unwrap();

        let opts = base_opts(&bad_repo);
        let err = render_mcp_config(&opts).unwrap_err();
        assert!(err.to_string().contains("UTF-8"), "got: {err}");
    }

    #[test]
    fn global_config_omits_repo_and_rejects_repo_or_db() {
        let dir = TestDir::new("global");
        let opts = McpConfigOptions {
            repo: None,
            db: None,
            no_refresh: false,
            global: true,
            server_name: "cairn",
            bin_override: Some("/usr/local/bin/cairn"),
        };
        let rendered = render_mcp_config(&opts).unwrap();
        let parsed: Value = serde_json::from_str(&rendered).unwrap();
        assert_eq!(
            parsed["mcpServers"]["cairn"]["command"].as_str().unwrap(),
            "/usr/local/bin/cairn"
        );
        assert_eq!(
            parsed["mcpServers"]["cairn"]["args"].as_array().unwrap(),
            &[json!("mcp")]
        );

        let no_ref = McpConfigOptions {
            no_refresh: true,
            ..opts
        };
        let rendered2 = render_mcp_config(&no_ref).unwrap();
        let parsed2: Value = serde_json::from_str(&rendered2).unwrap();
        assert_eq!(
            parsed2["mcpServers"]["cairn"]["args"].as_array().unwrap(),
            &[json!("--no-refresh"), json!("mcp")]
        );

        let with_repo = McpConfigOptions {
            repo: Some(dir.path()),
            ..opts
        };
        assert!(render_mcp_config(&with_repo).is_err());

        let db_file = dir.path().join("x.db");
        let with_db = McpConfigOptions {
            db: Some(&db_file),
            ..opts
        };
        assert!(render_mcp_config(&with_db).is_err());
    }
}
