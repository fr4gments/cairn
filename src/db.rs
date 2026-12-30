use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail};
use rusqlite::config::DbConfig;
use rusqlite::{Connection, OpenFlags, OptionalExtension, Transaction, TransactionBehavior, params};

use crate::model::{
    Confidence, EdgeKind, EdgeRecord, ExtractedFile, FileHotspotRecord, FileMeta, HotspotRecord,
    HotspotSort, Language, SymbolKind, SymbolRecord,
};
use crate::python_modules::{PythonModules, is_inside};
use crate::packages::Package;
use crate::receivers::{
    Link, Receivers, declaration_marks, extend_changed_names, load_packages, names_in,
};

const SCHEMA_VERSION: &str = "15";
const SCHEMA_VERSION_NUM: u32 = 15;

/// Incoming edges of a symbol. The unary `+` keeps SQLite off the low-selectivity `kind` and
/// `dst_symbol_id IS NULL` indexes: without it, each lookup reads most of the edges table
/// instead of using `idx_edges_dst_name`.
const INCOMING_EDGES_SQL: &str = "SELECT e.id, sf.path, e.src_symbol_id, ss.qualified_name,
        e.dst_symbol_id, df.path, ds.qualified_name,
        e.dst_name, e.kind, e.line, e.confidence
 FROM edges e
 JOIN files sf ON sf.id = e.src_file_id
 LEFT JOIN symbols ss ON ss.id = e.src_symbol_id
 LEFT JOIN files df ON df.id = e.dst_file_id
 LEFT JOIN symbols ds ON ds.id = e.dst_symbol_id
 WHERE e.dst_symbol_id = ?1
    OR (e.dst_name IN (?2, ?4)
        AND (sf.language = ?3
             OR (sf.language IN ('javascript', 'typescript')
                 AND ?3 IN ('javascript', 'typescript')))
        AND +e.kind IN ('calls', 'reads_uniform')
        AND e.confidence != 'external'
        AND (+e.dst_symbol_id IS NULL OR e.confidence = 'ambiguous'))
 ORDER BY sf.path ASC, e.line ASC";

/// Edges that called a symbol which no longer exists: unresolved or ambiguous ones, plus
/// (`?8 = 1`) those now linked by name to a homonym in another file. An ambiguous call with a
/// receiver is of the second kind: its link is a guess made from the name.
const REMOVED_SYMBOL_EDGES_SQL: &str = "SELECT e.id, sf.path, e.src_symbol_id, ss.qualified_name,
        e.dst_symbol_id, dsf.path, ds.qualified_name,
        e.dst_name, e.kind, e.line, e.confidence
 FROM edges e
 JOIN files sf ON sf.id = e.src_file_id
 LEFT JOIN symbols ss ON ss.id = e.src_symbol_id
 LEFT JOIN symbols ds ON ds.id = e.dst_symbol_id
 LEFT JOIN files dsf ON dsf.id = ds.file_id
 WHERE +e.kind IN ('calls', 'reads_uniform')
   AND (sf.language = ?3
        OR (sf.language IN ('javascript', 'typescript')
            AND ?3 IN ('javascript', 'typescript')))
   AND ((?8 = 0
         AND e.dst_name IN (?1, ?2, ?4, ?5, ?6, ?7, 'super::' || ?6)
         AND e.confidence != 'external'
         AND (+e.dst_symbol_id IS NULL
              OR (e.confidence = 'ambiguous' AND e.receiver IS NULL)))
        OR (?8 = 1
            AND e.dst_name IN (?1, ?2, ?4)
            AND (e.confidence = 'exact'
                 OR (e.confidence = 'ambiguous' AND e.receiver IS NOT NULL))
            AND +e.dst_symbol_id IS NOT NULL))
 ORDER BY sf.path ASC, e.line ASC";

/// What is known of types (see `ExtractedEdge::receiver` and `ExtractedFile::types`). The index
/// holds the receivers that say something.
const TYPES_SQL: &str = "CREATE TABLE IF NOT EXISTS types (
         file_id INTEGER NOT NULL REFERENCES files(id) ON DELETE CASCADE,
         name TEXT NOT NULL,
         type TEXT NOT NULL,
         PRIMARY KEY (file_id, name)
     ) WITHOUT ROWID;
     CREATE INDEX IF NOT EXISTS idx_types_name ON types(name);
     CREATE TABLE IF NOT EXISTS packages (
         language TEXT NOT NULL,
         name TEXT NOT NULL,
         path TEXT NOT NULL,
         dir TEXT NOT NULL
     );
     DROP INDEX IF EXISTS idx_symbols_file_id;
     CREATE INDEX IF NOT EXISTS idx_symbols_file_qualified ON symbols(file_id, qualified_name);
     CREATE INDEX IF NOT EXISTS idx_edges_receiver ON edges(receiver, dst_name)
         WHERE receiver IS NOT NULL AND receiver != '?';";

/// Deepest `super::super::...` chain resolved to a module file.
const MAX_SUPER_LEVELS: usize = 4;

/// A compact edge representation for whole-repo graph algorithms (e.g. dead-code analysis).
#[derive(Debug, Clone)]
pub struct CompactEdge {
    pub src_file_id: i64,
    pub src_symbol_id: Option<i64>,
    pub dst_symbol_id: Option<i64>,
    pub dst_file_id: Option<i64>,
    pub dst_name: String,
    pub kind: EdgeKind,
    pub line: u32,
    pub confidence: Confidence,
}

/// A parsed file ready to be applied inside a single atomic scan transaction.
#[derive(Debug, Clone)]
pub struct PendingFileUpdate {
    pub path: String,
    pub lang: Language,
    pub mtime_ns: i64,
    pub size_bytes: i64,
    pub line_count: u32,
    pub extracted: ExtractedFile,
}

/// Returns the default per-repository SQLite index path outside the repository:
/// `$XDG_CACHE_HOME/cairn/<hash32>.db` (or `~/.cache/cairn/<hash32>.db`, or
/// `%LOCALAPPDATA%\cairn\<hash32>.db` on Windows).
/// Canonicalizes the base env directory so OS symlinks like `/home -> var/home`
/// or macOS `/var -> /private/var` work while still keeping strict symlink checks
/// on `cairn/` and the database file itself.
pub fn default_db_path(repo_root: &Path) -> Result<PathBuf> {
    let base = resolve_cache_dir()?;
    let hash = hash_128_hex(path_raw_bytes(repo_root));
    Ok(base.join(format!("{hash}.db")))
}

fn resolve_cache_dir() -> Result<PathBuf> {
    let base = resolve_cache_base_from_vars(
        std::env::var_os("XDG_CACHE_HOME").as_deref(),
        std::env::var_os("HOME").as_deref(),
        std::env::var_os("LOCALAPPDATA").as_deref(),
        std::env::var_os("USERPROFILE").as_deref(),
    )?;
    cache_dir_from_base(&base)
}

fn resolve_cache_base_from_vars(
    xdg: Option<&std::ffi::OsStr>,
    home: Option<&std::ffi::OsStr>,
    local_appdata: Option<&std::ffi::OsStr>,
    userprofile: Option<&std::ffi::OsStr>,
) -> Result<PathBuf> {
    if let Some(v) = xdg
        && !v.is_empty()
    {
        Ok(PathBuf::from(v))
    } else if let Some(v) = home
        && !v.is_empty()
    {
        Ok(PathBuf::from(v).join(".cache"))
    } else if let Some(v) = local_appdata
        && !v.is_empty()
    {
        Ok(PathBuf::from(v))
    } else if let Some(v) = userprofile
        && !v.is_empty()
    {
        Ok(PathBuf::from(v).join(".cache"))
    } else {
        bail!(
            "none of XDG_CACHE_HOME, HOME, LOCALAPPDATA, or USERPROFILE is set; pass --db explicitly"
        )
    }
}

fn cache_dir_from_base(base: &Path) -> Result<PathBuf> {
    if !base.exists() {
        std::fs::create_dir_all(base)
            .with_context(|| format!("failed to create cache base {}", base.display()))?;
    }
    let canon_base = base
        .canonicalize()
        .with_context(|| format!("failed to canonicalize cache base {}", base.display()))?;
    Ok(canon_base.join("cairn"))
}

#[cfg(unix)]
fn path_raw_bytes(path: &Path) -> &[u8] {
    use std::os::unix::ffi::OsStrExt;
    path.as_os_str().as_bytes()
}

#[cfg(not(unix))]
fn path_raw_bytes(path: &Path) -> Vec<u8> {
    path.to_string_lossy().into_owned().into_bytes()
}

/// Deterministic 128-bit hex digest (two independently seeded FNV-1a 64-bit hashes).
fn hash_128_hex(bytes: impl AsRef<[u8]>) -> String {
    let mut h1: u64 = 0xcbf2_9ce4_8422_2325;
    let mut h2: u64 = 0x8422_2325_cbf2_9ce4;
    for b in bytes.as_ref() {
        h1 ^= *b as u64;
        h1 = h1.wrapping_mul(0x0100_0000_01b3);
        h2 ^= (*b as u64).rotate_left(3);
        h2 = h2
            .wrapping_mul(0x0000_0100_0000_01b3)
            .wrapping_add(0x9e37_79b9_7f4a_7c15);
    }
    format!("{h1:016x}{h2:016x}")
}

pub struct Database {
    conn: Connection,
}

impl Database {
    pub fn open(db_path: &Path) -> Result<Self> {
        // Reject symlinks on the target DB file itself.
        if let Ok(meta) = std::fs::symlink_metadata(db_path)
            && meta.file_type().is_symlink()
        {
            bail!("refusing to open symlink database: {}", db_path.display());
        }

        // Reject symlink leaf parent directory, create missing parents, then
        // canonicalize the parent so OS symlinks in ancestor paths (Fedora
        // `/home -> /var/home`, macOS `/var -> /private/var`) work with
        // `SQLITE_OPEN_NOFOLLOW` even for explicit `--db` paths.
        let open_path = if let Some(parent) = db_path.parent()
            && !parent.as_os_str().is_empty()
        {
            ensure_safe_directory(parent)?;
            let canon_parent = parent.canonicalize().with_context(|| {
                format!("failed to canonicalize db directory {}", parent.display())
            })?;
            let file_name = db_path
                .file_name()
                .with_context(|| format!("invalid database file path {}", db_path.display()))?;
            let resolved = canon_parent.join(file_name);
            if let Ok(meta) = std::fs::symlink_metadata(&resolved)
                && meta.file_type().is_symlink()
            {
                bail!("refusing to open symlink database: {}", resolved.display());
            }
            resolved
        } else {
            db_path.to_path_buf()
        };

        let flags = OpenFlags::SQLITE_OPEN_READ_WRITE
            | OpenFlags::SQLITE_OPEN_CREATE
            | OpenFlags::SQLITE_OPEN_NOFOLLOW;
        let conn = Connection::open_with_flags(&open_path, flags)
            .with_context(|| format!("failed to open sqlite db {}", open_path.display()))?;

        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            std::fs::set_permissions(&open_path, std::fs::Permissions::from_mode(0o600))
                .with_context(|| {
                    format!("failed to secure permissions on {}", open_path.display())
                })?;
        }

        let mut db = Self { conn };
        db.configure_pragmas()?;
        db.reject_untrusted_objects()?;
        db.init_schema()?;
        Ok(db)
    }

    pub fn open_in_memory() -> Result<Self> {
        let conn = Connection::open_in_memory().context("failed to open in-memory sqlite db")?;
        let mut db = Self { conn };
        db.configure_pragmas()?;
        db.init_schema()?;
        Ok(db)
    }

    fn configure_pragmas(&self) -> Result<()> {
        self.conn
            .set_db_config(DbConfig::SQLITE_DBCONFIG_DEFENSIVE, true)
            .context("failed to enable SQLITE_DBCONFIG_DEFENSIVE")?;
        self.conn.execute_batch(
            "PRAGMA trusted_schema = OFF;
             PRAGMA cell_size_check = ON;
             PRAGMA journal_mode = WAL;
             PRAGMA busy_timeout = 5000;
             PRAGMA foreign_keys = ON;
             PRAGMA synchronous = NORMAL;",
        )?;
        Ok(())
    }

    fn reject_untrusted_objects(&self) -> Result<()> {
        let count: i64 = self.conn.query_row(
            "SELECT COUNT(*) FROM sqlite_master WHERE type IN ('trigger', 'view')",
            [],
            |r| r.get(0),
        )?;
        if count > 0 {
            bail!(
                "refusing untrusted database containing {count} trigger(s) or view(s)"
            );
        }
        Ok(())
    }

    fn init_schema(&mut self) -> Result<()> {
        // Fast read-only check so readers never block on a write lock (BEGIN IMMEDIATE)
        // when the schema is already initialized at the expected version.
        if schema_is_current(&self.conn)? {
            return Ok(());
        }

        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;

        if schema_is_current(&tx)? {
            tx.commit()?;
            return Ok(());
        }

        let has_files: bool = tx.query_row(
            "SELECT EXISTS(SELECT 1 FROM sqlite_master WHERE type = 'table' AND name = 'files')",
            [],
            |r| r.get(0),
        )?;

        let current_version = current_schema_version(&tx)?;
        if has_files {
            if let Some(ref v_str) = current_version
                && let Ok(v_num) = v_str.parse::<u32>()
                && v_num > SCHEMA_VERSION_NUM
            {
                bail!(
                    "index database uses newer schema version {v_num} (this cairn supports up to v{SCHEMA_VERSION_NUM}); upgrade cairn or remove the cache file"
                );
            }
        }
        let version_num = current_version.as_deref().and_then(|v| v.parse::<u32>().ok());
        if has_files && let Some(from @ 2..) = version_num {
            // Calls remember what they are made on, one language after the other: the files of
            // those that the index does not know yet are re-extracted on the next refresh.
            if !table_has_column(&tx, "edges", "receiver")? {
                tx.execute_batch("ALTER TABLE edges ADD COLUMN receiver TEXT;")?;
            }
            tx.execute_batch(TYPES_SQL)?;
            for (since, language) in [
                (10, "python"),
                (11, "zig"),
                (12, "rust"),
                (13, "cpp"),
                (14, "javascript"),
                (14, "typescript"),
                (15, "javascript"),
                (15, "typescript"),
            ] {
                if from < since {
                    tx.execute("UPDATE files SET mtime_ns = -1 WHERE language = ?1", [language])?;
                }
            }
        }
        if has_files && let Some(8..) = version_num {
            // v8 -> v9: adds Zig and GLSL languages without altering existing indexed symbols.
            tx.execute(
                "INSERT INTO meta(key, value) VALUES ('schema_version', ?1)
                 ON CONFLICT(key) DO UPDATE SET value = excluded.value",
                params![SCHEMA_VERSION],
            )?;
            tx.commit()?;
            return Ok(());
        }
        if has_files && matches!(current_version.as_deref(), Some("5") | Some("6") | Some("7")) {
            // v5/v6/v7 -> v8: link Rust `module::fn` calls now, and force Rust files to re-extract
            // on the next refresh so `std::`, inline-module, and turbofish (`f::<T>()`) calls get
            // their precise paths.
            tx.execute("UPDATE files SET mtime_ns = -1 WHERE language = 'rust'", [])?;
            resolve_edges_in_tx(&tx)?;
            tx.execute(
                "INSERT INTO meta(key, value) VALUES ('schema_version', ?1)
                 ON CONFLICT(key) DO UPDATE SET value = excluded.value",
                params![SCHEMA_VERSION],
            )?;
            tx.commit()?;
            return Ok(());
        }
        if has_files && matches!(current_version.as_deref(), Some("2") | Some("3") | Some("4")) {
            if current_version.as_deref() == Some("2") {
                tx.execute_batch("CREATE INDEX IF NOT EXISTS idx_edges_kind ON edges(kind);")?;
            }
            if !table_has_column(&tx, "symbols", "is_declaration")? {
                tx.execute_batch(
                    "ALTER TABLE symbols ADD COLUMN is_declaration INTEGER NOT NULL DEFAULT 0;",
                )?;
            }
            // Force Rust and C++ files to re-extract on the next refresh so trait signatures
            // and header prototypes receive accurate `is_declaration = 1` flags.
            tx.execute(
                "UPDATE files SET mtime_ns = -1 WHERE language IN ('rust', 'cpp')",
                [],
            )?;
            resolve_edges_in_tx(&tx)?;
            tx.execute(
                "INSERT INTO meta(key, value) VALUES ('schema_version', ?1)
                 ON CONFLICT(key) DO UPDATE SET value = excluded.value",
                params![SCHEMA_VERSION],
            )?;
            tx.commit()?;
            return Ok(());
        }

        if has_files {
            tx.execute_batch(
                "DROP TABLE IF EXISTS symbols_fts;
                 DROP TABLE IF EXISTS edges;
                 DROP TABLE IF EXISTS types;
                 DROP TABLE IF EXISTS packages;
                 DROP TABLE IF EXISTS symbols;
                 DROP TABLE IF EXISTS files;
                 DROP TABLE IF EXISTS meta;",
            )?;
        }

        tx.execute_batch(
            "CREATE TABLE IF NOT EXISTS meta (
                 key TEXT PRIMARY KEY,
                 value TEXT NOT NULL
             );

             CREATE TABLE IF NOT EXISTS files (
                 id INTEGER PRIMARY KEY,
                 path TEXT UNIQUE NOT NULL,
                 language TEXT NOT NULL,
                 mtime_ns INTEGER NOT NULL,
                 size_bytes INTEGER NOT NULL,
                 line_count INTEGER NOT NULL
             );

             CREATE TABLE IF NOT EXISTS symbols (
                 id INTEGER PRIMARY KEY,
                 file_id INTEGER NOT NULL REFERENCES files(id) ON DELETE CASCADE,
                 parent_id INTEGER,
                 kind TEXT NOT NULL,
                 name TEXT NOT NULL,
                 qualified_name TEXT NOT NULL,
                 signature TEXT NOT NULL,
                 doc TEXT NOT NULL,
                 start_line INTEGER NOT NULL,
                 end_line INTEGER NOT NULL,
                 is_declaration INTEGER NOT NULL DEFAULT 0
             );

             CREATE TABLE IF NOT EXISTS edges (
                 id INTEGER PRIMARY KEY,
                 src_file_id INTEGER NOT NULL REFERENCES files(id) ON DELETE CASCADE,
                 src_symbol_id INTEGER REFERENCES symbols(id) ON DELETE CASCADE,
                 dst_symbol_id INTEGER REFERENCES symbols(id) ON DELETE SET NULL,
                 dst_file_id INTEGER REFERENCES files(id) ON DELETE SET NULL,
                 dst_name TEXT NOT NULL,
                 kind TEXT NOT NULL,
                 line INTEGER NOT NULL,
                 confidence TEXT NOT NULL,
                 receiver TEXT
             );

             CREATE VIRTUAL TABLE IF NOT EXISTS symbols_fts USING fts5(
                 symbol_id UNINDEXED,
                 name,
                 qualified_name,
                 signature,
                 doc,
                 file_path,
                 tokenize='unicode61 tokenchars _'
             );

             CREATE INDEX IF NOT EXISTS idx_symbols_name ON symbols(name);
             CREATE INDEX IF NOT EXISTS idx_symbols_qualified_name ON symbols(qualified_name);
             CREATE INDEX IF NOT EXISTS idx_edges_src_symbol_id ON edges(src_symbol_id);
             CREATE INDEX IF NOT EXISTS idx_edges_dst_symbol_id ON edges(dst_symbol_id);
             CREATE INDEX IF NOT EXISTS idx_edges_dst_name ON edges(dst_name);
             CREATE INDEX IF NOT EXISTS idx_edges_dst_file_id ON edges(dst_file_id);
             CREATE INDEX IF NOT EXISTS idx_edges_src_file_id ON edges(src_file_id);
             CREATE INDEX IF NOT EXISTS idx_edges_kind ON edges(kind);",
        )?;
        tx.execute_batch(TYPES_SQL)?;

        tx.execute(
            "INSERT INTO meta(key, value) VALUES ('schema_version', ?1)
             ON CONFLICT(key) DO UPDATE SET value = excluded.value",
            params![SCHEMA_VERSION],
        )?;

        tx.commit()?;
        Ok(())
    }

    pub fn get_all_files(&self) -> Result<HashMap<String, FileMeta>> {
        let mut stmt = self
            .conn
            .prepare("SELECT id, path, language, mtime_ns, size_bytes, line_count FROM files")?;
        let rows = stmt.query_map([], |row| {
            Ok(FileMeta {
                id: row.get(0)?,
                path: row.get(1)?,
                language: row.get(2)?,
                mtime_ns: row.get(3)?,
                size_bytes: row.get(4)?,
                line_count: row.get(5)?,
            })
        })?;
        let mut map = HashMap::new();
        for row in rows {
            let meta = row?;
            map.insert(meta.path.clone(), meta);
        }
        Ok(map)
    }

    pub fn check_schema(&mut self) -> Result<()> {
        if schema_is_current(&self.conn)? {
            return Ok(());
        }
        ensure_schema_not_newer(&self.conn)?;
        // DB was recreated/downgraded to an older schema while this handle was open.
        self.init_schema()
    }

    pub fn set_meta(&self, key: &str, value: &str) -> Result<()> {
        self.conn.execute(
            "INSERT INTO meta(key, value) VALUES (?1, ?2)
             ON CONFLICT(key) DO UPDATE SET value = excluded.value",
            params![key, value],
        )?;
        Ok(())
    }

    /// Atomically applies all file updates and removals, re-resolves edges (incrementally
    /// when a small subset of the repo changed, otherwise in full), and updates metadata
    /// inside a single `IMMEDIATE` transaction.
    pub fn apply_scan_batch(
        &mut self,
        updates: &[PendingFileUpdate],
        removed: &[String],
        repo_root_str: &str,
        now_unix: u64,
    ) -> Result<()> {
        self.apply_scan(updates, removed, None, repo_root_str, now_unix)
    }

    /// Packages of the repository, as given to the last `apply_scan`.
    pub fn packages(&self) -> Result<Vec<Package>> {
        load_packages(&self.conn)
    }

    /// Same as `apply_scan_batch`, with the packages of the repository when they changed.
    pub fn apply_scan(
        &mut self,
        updates: &[PendingFileUpdate],
        removed: &[String],
        packages: Option<&[Package]>,
        repo_root_str: &str,
        now_unix: u64,
    ) -> Result<()> {
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        ensure_schema_not_newer(&tx)?;
        if let Some(packages) = packages {
            tx.execute("DELETE FROM packages", [])?;
            let mut stmt = tx.prepare(
                "INSERT INTO packages(language, name, path, dir) VALUES (?1, ?2, ?3, ?4)",
            )?;
            for p in packages {
                stmt.execute(params![p.language, p.name, p.path, p.dir])?;
            }
        }

        let existing_file_count: i64 =
            tx.query_row("SELECT COUNT(*) FROM files", [], |r| r.get(0))?;
        let changed_count = updates.len() + removed.len();
        let use_incremental =
            existing_file_count > 0 && changed_count * 4 < (existing_file_count as usize).max(1);

        let mut dirty_symbol_names: HashSet<String> = HashSet::new();
        let mut lookup_names: HashSet<String> = HashSet::new();
        let mut had_path_changes = !removed.is_empty();
        // Files that decide where an import leads.
        let mut had_module_changes = removed
            .iter()
            .any(|p| [".py", ".pyi", ".zig"].iter().any(|ext| p.ends_with(ext)));
        // Files that are modules by their place: any path may lead elsewhere.
        let mut had_layout_changes =
            packages.is_some() || removed.iter().any(|p| is_module_by_place(p));

        // Declarations that changed, and calls that lose the symbol they are linked to.
        let mut changed_names: HashSet<String> = HashSet::new();
        let mut unlinked_edges: Vec<i64> = Vec::new();

        if use_incremental {
            let mut exists_stmt = tx.prepare("SELECT 1 FROM files WHERE path = ?1")?;
            let mut sym_stmt = tx.prepare(
                "SELECT s.name, s.qualified_name, f.language
                 FROM symbols s
                 JOIN files f ON f.id = s.file_id
                 WHERE f.path = ?1",
            )?;

            for old_path in removed {
                let rows = sym_stmt.query_map(params![old_path], |r| {
                    Ok((
                        r.get::<_, String>(0)?,
                        r.get::<_, String>(1)?,
                        r.get::<_, String>(2)?,
                    ))
                })?;
                for row in rows {
                    let (name, qname, lang) = row?;
                    if lang == "rust" && !qname.contains("::") {
                        insert_rust_module_dirty_aliases(&mut dirty_symbol_names, old_path, &name);
                    } else if lang == "zig" && !qname.contains("::") {
                        insert_zig_module_dirty_aliases(&mut dirty_symbol_names, old_path, &name);
                    }
                    dirty_symbol_names.insert(name);
                    insert_qname_and_suffixes(&mut dirty_symbol_names, &qname);
                }
            }

            for u in updates {
                let exists = exists_stmt
                    .query_row(params![u.path], |_| Ok(()))
                    .optional()?
                    .is_some();
                if !exists {
                    had_path_changes = true;
                    had_module_changes |= matches!(u.lang, Language::Python | Language::Zig);
                    had_layout_changes |= is_module_by_place(&u.path);
                } else {
                    let rows = sym_stmt.query_map(params![u.path], |r| {
                        Ok((
                            r.get::<_, String>(0)?,
                            r.get::<_, String>(1)?,
                            r.get::<_, String>(2)?,
                        ))
                    })?;
                    for row in rows {
                        let (name, qname, lang) = row?;
                        if lang == "rust" && !qname.contains("::") {
                            insert_rust_module_dirty_aliases(
                                &mut dirty_symbol_names,
                                &u.path,
                                &name,
                            );
                        } else if lang == "zig" && !qname.contains("::") {
                            insert_zig_module_dirty_aliases(
                                &mut dirty_symbol_names,
                                &u.path,
                                &name,
                            );
                        }
                        dirty_symbol_names.insert(name);
                        insert_qname_and_suffixes(&mut dirty_symbol_names, &qname);
                    }
                }
                for sym in &u.extracted.symbols {
                    if u.lang == Language::Rust && !sym.qualified_name.contains("::") {
                        insert_rust_module_dirty_aliases(
                            &mut dirty_symbol_names,
                            &u.path,
                            &sym.name,
                        );
                    } else if u.lang == Language::Zig && !sym.qualified_name.contains("::") {
                        insert_zig_module_dirty_aliases(
                            &mut dirty_symbol_names,
                            &u.path,
                            &sym.name,
                        );
                    }
                    dirty_symbol_names.insert(sym.name.clone());
                    insert_qname_and_suffixes(&mut dirty_symbol_names, &sym.qualified_name);
                }
                for edge in &u.extracted.edges {
                    if !matches!(edge.kind, EdgeKind::IncludesFile) {
                        lookup_names.insert(edge.dst_name.clone());
                        if let Some((_, tail)) = edge.dst_name.rsplit_once("::") {
                            lookup_names.insert(tail.to_string());
                        }
                    }
                }
            }

            let mut edge_stmt = tx.prepare(
                "SELECT e.id FROM files f
                 JOIN symbols s ON s.file_id = f.id
                 JOIN edges e ON e.dst_symbol_id = s.id
                 WHERE f.path = ?1 AND e.receiver IS NOT NULL AND e.receiver != '?'",
            )?;
            let nothing = ExtractedFile::default();
            for (path, new) in removed
                .iter()
                .map(|path| (path, &nothing))
                .chain(updates.iter().map(|u| (&u.path, &u.extracted)))
            {
                changed_names.extend(changed_declarations(&tx, path, new)?);
                for id in edge_stmt.query_map(params![path], |r| r.get(0))? {
                    unlinked_edges.push(id?);
                }
            }
            had_layout_changes |= changed_names.contains("*");
            extend_changed_names(&tx, &mut changed_names, had_module_changes)?;
            lookup_names.extend(dirty_symbol_names.iter().cloned());
        }

        for old_path in removed {
            remove_file_in_tx(&tx, old_path)?;
        }
        let mut updated_file_ids: Vec<i64> = Vec::with_capacity(updates.len());
        for u in updates {
            let fid = replace_file_in_tx(
                &tx,
                &u.path,
                u.lang,
                u.mtime_ns,
                u.size_bytes,
                u.line_count,
                &u.extracted,
            )?;
            updated_file_ids.push(fid);
        }

        if use_incremental {
            resolve_edges_incremental_in_tx(
                &tx,
                &updated_file_ids,
                &dirty_symbol_names,
                &lookup_names,
                &changed_names,
                &unlinked_edges,
                had_path_changes,
                had_module_changes,
                had_layout_changes,
            )?;
        } else {
            resolve_edges_in_tx(&tx)?;
        }

        tx.execute(
            "INSERT INTO meta(key, value) VALUES ('last_scan_unix', ?1)
             ON CONFLICT(key) DO UPDATE SET value = excluded.value",
            params![now_unix.to_string()],
        )?;
        tx.execute(
            "INSERT INTO meta(key, value) VALUES ('repo_root', ?1)
             ON CONFLICT(key) DO UPDATE SET value = excluded.value",
            params![repo_root_str],
        )?;

        tx.commit()?;
        Ok(())
    }

    pub fn replace_file_data(
        &mut self,
        path: &str,
        lang: Language,
        mtime_ns: i64,
        size_bytes: i64,
        line_count: u32,
        extracted: &ExtractedFile,
    ) -> Result<()> {
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        ensure_schema_not_newer(&tx)?;
        replace_file_in_tx(&tx, path, lang, mtime_ns, size_bytes, line_count, extracted)?;
        tx.commit()?;
        Ok(())
    }

    pub fn remove_file(&mut self, path: &str) -> Result<()> {
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        ensure_schema_not_newer(&tx)?;
        remove_file_in_tx(&tx, path)?;
        tx.commit()?;
        Ok(())
    }

    pub fn resolve_edges(&mut self) -> Result<()> {
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        ensure_schema_not_newer(&tx)?;
        resolve_edges_in_tx(&tx)?;
        tx.commit()?;
        Ok(())
    }

    pub fn totals(&self) -> Result<(usize, usize, usize)> {
        let files: i64 = self
            .conn
            .query_row("SELECT COUNT(*) FROM files", [], |r| r.get(0))?;
        let symbols: i64 = self
            .conn
            .query_row("SELECT COUNT(*) FROM symbols", [], |r| r.get(0))?;
        let edges: i64 = self
            .conn
            .query_row("SELECT COUNT(*) FROM edges", [], |r| r.get(0))?;
        Ok((files as usize, symbols as usize, edges as usize))
    }

    pub fn counts_by_language(&self) -> Result<Vec<(String, usize, usize)>> {
        let mut stmt = self.conn.prepare(
            "SELECT f.language, COUNT(DISTINCT f.id) AS file_cnt, COUNT(s.id) AS sym_cnt
             FROM files f
             LEFT JOIN symbols s ON s.file_id = f.id
             GROUP BY f.language
             ORDER BY sym_cnt DESC, f.language ASC",
        )?;
        let rows = stmt.query_map([], |row| {
            Ok((
                row.get::<_, String>(0)?,
                row.get::<_, i64>(1)? as usize,
                row.get::<_, i64>(2)? as usize,
            ))
        })?;
        rows.collect::<rusqlite::Result<Vec<_>>>()
            .map_err(Into::into)
    }

    pub fn dir_counts(&self, limit: usize) -> Result<Vec<(String, usize, usize)>> {
        let mut stmt = self.conn.prepare(
            "SELECT f.path, COUNT(s.id) AS sym_cnt
             FROM files f
             LEFT JOIN symbols s ON s.file_id = f.id
             GROUP BY f.id",
        )?;
        let rows = stmt.query_map([], |row| {
            Ok((row.get::<_, String>(0)?, row.get::<_, i64>(1)? as usize))
        })?;

        let mut dirs: HashMap<String, (usize, usize)> = HashMap::new();
        for row in rows {
            let (path, sym_cnt) = row?;
            let dir = parent_dir(&path).to_string();
            let dir_key = if dir.is_empty() { ".".to_string() } else { dir };
            let entry = dirs.entry(dir_key).or_insert((0, 0));
            entry.0 += 1;
            entry.1 += sym_cnt;
        }

        let mut out: Vec<(String, usize, usize)> = dirs
            .into_iter()
            .map(|(dir, (fc, sc))| (dir, fc, sc))
            .collect();
        out.sort_by(|a, b| b.2.cmp(&a.2).then_with(|| a.0.cmp(&b.0)));
        out.truncate(limit);
        Ok(out)
    }

    pub fn entry_points(&self, limit: usize) -> Result<Vec<SymbolRecord>> {
        let mut stmt = self.conn.prepare(
            "SELECT s.id, s.file_id, f.path, f.language, s.parent_id, s.kind, s.name,
                    s.qualified_name, s.signature, s.doc, s.start_line, s.end_line, s.is_declaration
             FROM symbols s
             JOIN files f ON f.id = s.file_id
             WHERE s.kind = 'shader' OR s.name = 'main'
             ORDER BY f.path ASC, s.start_line ASC
             LIMIT ?1",
        )?;
        let rows = stmt.query_map(params![limit as i64], map_symbol_row)?;
        rows.collect::<rusqlite::Result<Vec<_>>>()
            .map_err(Into::into)
    }

    pub fn find_files_matching(&self, query: &str) -> Result<Vec<FileMeta>> {
        let q = query.replace('\\', "/");
        let q_trimmed = q.trim_start_matches("./");

        let exact = self.query_files(
            "SELECT id, path, language, mtime_ns, size_bytes, line_count FROM files WHERE path = ?1 ORDER BY path ASC",
            q_trimmed,
        )?;
        if !exact.is_empty() {
            return Ok(exact);
        }

        let suffix_pat = format!("%/{}", escape_like(q_trimmed));
        let suffix = self.query_files(
            "SELECT id, path, language, mtime_ns, size_bytes, line_count FROM files WHERE path LIKE ?1 ESCAPE '\\' ORDER BY path ASC",
            &suffix_pat,
        )?;
        if !suffix.is_empty() {
            return Ok(suffix);
        }

        let sub_pat = format!("%{}%", escape_like(q_trimmed));
        self.query_files(
            "SELECT id, path, language, mtime_ns, size_bytes, line_count FROM files WHERE path LIKE ?1 ESCAPE '\\' ORDER BY path ASC",
            &sub_pat,
        )
    }

    fn query_files(&self, sql: &str, param: &str) -> Result<Vec<FileMeta>> {
        let mut stmt = self.conn.prepare(sql)?;
        let rows = stmt.query_map(params![param], |row| {
            Ok(FileMeta {
                id: row.get(0)?,
                path: row.get(1)?,
                language: row.get(2)?,
                mtime_ns: row.get(3)?,
                size_bytes: row.get(4)?,
                line_count: row.get(5)?,
            })
        })?;
        rows.collect::<rusqlite::Result<Vec<_>>>()
            .map_err(Into::into)
    }

    pub fn symbols_in_file(&self, file_id: i64) -> Result<Vec<SymbolRecord>> {
        let mut stmt = self.conn.prepare(
            "SELECT s.id, s.file_id, f.path, f.language, s.parent_id, s.kind, s.name,
                    s.qualified_name, s.signature, s.doc, s.start_line, s.end_line, s.is_declaration
             FROM symbols s
             JOIN files f ON f.id = s.file_id
             WHERE s.file_id = ?1
             ORDER BY s.start_line ASC, s.id ASC",
        )?;
        let rows = stmt.query_map(params![file_id], map_symbol_row)?;
        rows.collect::<rusqlite::Result<Vec<_>>>()
            .map_err(Into::into)
    }

    pub fn search_fts(
        &self,
        query: &str,
        lang: Option<Language>,
        kind: Option<SymbolKind>,
        limit: usize,
    ) -> Result<Vec<SymbolRecord>> {
        let fts_query = build_fts_query(query);
        if let Some(ref fts_q) = fts_query {
            let results = self.search_fts_raw(fts_q, query.trim(), lang, kind, limit)?;
            if !results.is_empty() {
                return Ok(results);
            }
        }
        self.search_like(query, lang, kind, limit)
    }

    pub fn search_fts_relaxed(
        &self,
        query: &str,
        lang: Option<Language>,
        kind: Option<SymbolKind>,
        limit: usize,
    ) -> Result<Vec<SymbolRecord>> {
        let strict = self.search_fts(query, lang, kind, limit)?;
        if !strict.is_empty() {
            return Ok(strict);
        }
        if let Some(or_q) = build_fts_or_query(query) {
            return self.search_fts_raw(&or_q, query.trim(), lang, kind, limit);
        }
        Ok(Vec::new())
    }

    fn search_fts_raw(
        &self,
        fts_query: &str,
        raw_query: &str,
        lang: Option<Language>,
        kind: Option<SymbolKind>,
        limit: usize,
    ) -> Result<Vec<SymbolRecord>> {
        let lang_str = lang.map(|l| l.as_str().to_string());
        let kind_str = kind.map(|k| k.as_str().to_string());

        let mut stmt = self.conn.prepare(
            "SELECT s.id, s.file_id, f.path, f.language, s.parent_id, s.kind, s.name,
                    s.qualified_name, s.signature, s.doc, s.start_line, s.end_line, s.is_declaration
             FROM symbols_fts
             JOIN symbols s ON s.id = symbols_fts.rowid
             JOIN files f ON f.id = s.file_id
             WHERE symbols_fts MATCH ?1
               AND (?2 IS NULL OR f.language = ?2)
               AND (?3 IS NULL OR s.kind = ?3)
             ORDER BY
                 CASE
                     WHEN s.name = ?5 OR s.qualified_name = ?5 THEN 0
                     WHEN LOWER(s.name) = LOWER(?5) OR LOWER(s.qualified_name) = LOWER(?5) THEN 1
                     ELSE 2
                 END ASC,
                 CASE WHEN s.kind = 'impl' THEN 1 ELSE 0 END ASC,
                 bm25(symbols_fts, 0.0, 10.0, 8.0, 3.0, 1.0, 1.0) ASC,
                 s.name ASC
             LIMIT ?4",
        )?;
        let rows = stmt.query_map(
            params![fts_query, lang_str, kind_str, limit as i64, raw_query],
            map_symbol_row,
        )?;
        rows.collect::<rusqlite::Result<Vec<_>>>()
            .map_err(Into::into)
    }

    fn search_like(
        &self,
        query: &str,
        lang: Option<Language>,
        kind: Option<SymbolKind>,
        limit: usize,
    ) -> Result<Vec<SymbolRecord>> {
        let pat = format!("%{}%", escape_like(query.trim()));
        let lang_str = lang.map(|l| l.as_str().to_string());
        let kind_str = kind.map(|k| k.as_str().to_string());

        let mut stmt = self.conn.prepare(
            "SELECT s.id, s.file_id, f.path, f.language, s.parent_id, s.kind, s.name,
                    s.qualified_name, s.signature, s.doc, s.start_line, s.end_line, s.is_declaration
             FROM symbols s
             JOIN files f ON f.id = s.file_id
             WHERE (s.qualified_name LIKE ?1 ESCAPE '\\' OR s.name LIKE ?1 ESCAPE '\\' OR s.signature LIKE ?1 ESCAPE '\\' OR s.doc LIKE ?1 ESCAPE '\\' OR f.path LIKE ?1 ESCAPE '\\')
               AND (?2 IS NULL OR f.language = ?2)
               AND (?3 IS NULL OR s.kind = ?3)
             ORDER BY
                 CASE
                     WHEN s.name = ?4 OR s.qualified_name = ?4 THEN 0
                     WHEN LOWER(s.name) = LOWER(?4) OR LOWER(s.qualified_name) = LOWER(?4) THEN 1
                     ELSE 2
                 END ASC,
                 CASE WHEN s.kind = 'impl' THEN 1 ELSE 0 END ASC,
                 f.path ASC, s.start_line ASC
             LIMIT ?5",
        )?;
        let rows = stmt.query_map(
            params![pat, lang_str, kind_str, query.trim(), limit as i64],
            map_symbol_row,
        )?;
        rows.collect::<rusqlite::Result<Vec<_>>>()
            .map_err(Into::into)
    }

    pub fn get_symbol_by_id(&self, id: i64) -> Result<Option<SymbolRecord>> {
        self.conn
            .query_row(
                "SELECT s.id, s.file_id, f.path, f.language, s.parent_id, s.kind, s.name,
                        s.qualified_name, s.signature, s.doc, s.start_line, s.end_line, s.is_declaration
                 FROM symbols s
                 JOIN files f ON f.id = s.file_id
                 WHERE s.id = ?1",
                params![id],
                map_symbol_row,
            )
            .optional()
            .map_err(Into::into)
    }

    pub fn find_symbols_by_name(
        &self,
        name: &str,
        file_suffix: Option<&str>,
    ) -> Result<Vec<SymbolRecord>> {
        if let Some(suffix) = file_suffix {
            let norm = suffix.replace('\\', "/");
            let norm = norm.trim_start_matches("./");
            let suffix_pat = format!("%/{}", escape_like(norm));
            let mut stmt = self.conn.prepare(
                "SELECT s.id, s.file_id, f.path, f.language, s.parent_id, s.kind, s.name,
                        s.qualified_name, s.signature, s.doc, s.start_line, s.end_line, s.is_declaration
                 FROM symbols s
                 JOIN files f ON f.id = s.file_id
                 WHERE (s.qualified_name = ?1 OR s.name = ?1)
                   AND (f.path = ?2 OR f.path LIKE ?3 ESCAPE '\\')
                 ORDER BY CASE WHEN s.qualified_name = ?1 THEN 0 ELSE 1 END,
                          f.path ASC, s.start_line ASC",
            )?;
            let rows = stmt.query_map(params![name, norm, suffix_pat], map_symbol_row)?;
            return rows
                .collect::<rusqlite::Result<Vec<_>>>()
                .map_err(Into::into);
        }

        let mut stmt = self.conn.prepare(
            "SELECT s.id, s.file_id, f.path, f.language, s.parent_id, s.kind, s.name,
                    s.qualified_name, s.signature, s.doc, s.start_line, s.end_line, s.is_declaration
             FROM symbols s
             JOIN files f ON f.id = s.file_id
             WHERE s.qualified_name = ?1 OR s.name = ?1
             ORDER BY CASE WHEN s.qualified_name = ?1 THEN 0 ELSE 1 END,
                      f.path ASC, s.start_line ASC",
        )?;
        let rows = stmt.query_map(params![name], map_symbol_row)?;
        rows.collect::<rusqlite::Result<Vec<_>>>()
            .map_err(Into::into)
    }

    pub fn incoming_edges_for_symbol(&self, sym: &SymbolRecord) -> Result<Vec<EdgeRecord>> {
        let mod_alias = if sym.language == "rust" && !sym.qualified_name.contains("::") {
            rust_module_name_for_path(&sym.file_path)
                .map(|m| format!("{m}::{}", sym.name))
                .unwrap_or_default()
        } else if sym.language == "zig" && !sym.qualified_name.contains("::") {
            zig_module_name_for_path(&sym.file_path)
                .map(|m| format!("{m}::{}", sym.name))
                .unwrap_or_default()
        } else {
            String::new()
        };
        let mut stmt = self.conn.prepare(INCOMING_EDGES_SQL)?;
        let rows = stmt.query_map(
            params![sym.id, sym.name, sym.language, mod_alias],
            map_edge_row,
        )?;
        rows.collect::<rusqlite::Result<Vec<_>>>()
            .map_err(Into::into)
    }

    /// Calls that used to reach a symbol which is gone from the index. With `homonyms`, returns
    /// instead the calls that are now linked to a same-named symbol of another file: only the
    /// name matched, so they may have targeted the removed symbol.
    pub fn incoming_edges_for_removed_symbol(
        &self,
        name: &str,
        qualified_name: &str,
        file_path: &str,
        language: &str,
        homonyms: bool,
    ) -> Result<Vec<EdgeRecord>> {
        let mut mod_alias = String::new();
        let mut crate_alias = String::new();
        let mut super_alias = String::new();
        let mut self_alias = String::new();
        if language == "rust" && !qualified_name.contains("::") {
            if let Some(m) = rust_module_name_for_path(file_path) {
                mod_alias = format!("{m}::{name}");
            }
            crate_alias = format!("crate::{name}");
            super_alias = format!("super::{name}");
            self_alias = format!("self::{name}");
        } else if language == "zig" && !qualified_name.contains("::") {
            if let Some(m) = zig_module_name_for_path(file_path) {
                mod_alias = format!("{m}::{name}");
            }
        }
        let mut stmt = self.conn.prepare(REMOVED_SYMBOL_EDGES_SQL)?;
        let rows = stmt.query_map(
            params![
                name,
                qualified_name,
                language,
                mod_alias,
                crate_alias,
                super_alias,
                self_alias,
                homonyms as i64
            ],
            map_edge_row,
        )?;
        rows.collect::<rusqlite::Result<Vec<_>>>()
            .map_err(Into::into)
    }

    pub fn incoming_includes_for_file(&self, file_id: i64) -> Result<Vec<EdgeRecord>> {
        let mut stmt = self.conn.prepare(
            "SELECT e.id, sf.path, e.src_symbol_id, ss.qualified_name,
                    e.dst_symbol_id, df.path, ds.qualified_name,
                    e.dst_name, e.kind, e.line, e.confidence
             FROM edges e
             JOIN files sf ON sf.id = e.src_file_id
             LEFT JOIN symbols ss ON ss.id = e.src_symbol_id
             LEFT JOIN files df ON df.id = e.dst_file_id
             LEFT JOIN symbols ds ON ds.id = e.dst_symbol_id
             WHERE e.dst_file_id = ?1 AND e.kind = 'includes_file'
             ORDER BY sf.path ASC, e.line ASC",
        )?;
        let rows = stmt.query_map(params![file_id], map_edge_row)?;
        rows.collect::<rusqlite::Result<Vec<_>>>()
            .map_err(Into::into)
    }

    pub fn outgoing_edges_for_symbol(&self, sym_id: i64) -> Result<Vec<EdgeRecord>> {
        let mut stmt = self.conn.prepare(
            "SELECT e.id, sf.path, e.src_symbol_id, ss.qualified_name,
                    e.dst_symbol_id, df.path, ds.qualified_name,
                    e.dst_name, e.kind, e.line, e.confidence
             FROM edges e
             JOIN files sf ON sf.id = e.src_file_id
             LEFT JOIN symbols ss ON ss.id = e.src_symbol_id
             LEFT JOIN files df ON df.id = e.dst_file_id
             LEFT JOIN symbols ds ON ds.id = e.dst_symbol_id
             WHERE e.src_symbol_id = ?1
             ORDER BY e.line ASC, e.id ASC",
        )?;
        let rows = stmt.query_map(params![sym_id], map_edge_row)?;
        rows.collect::<rusqlite::Result<Vec<_>>>()
            .map_err(Into::into)
    }

    pub fn outgoing_includes_for_file(&self, file_id: i64) -> Result<Vec<EdgeRecord>> {
        let mut stmt = self.conn.prepare(
            "SELECT e.id, sf.path, e.src_symbol_id, ss.qualified_name,
                    e.dst_symbol_id, df.path, ds.qualified_name,
                    e.dst_name, e.kind, e.line, e.confidence
             FROM edges e
             JOIN files sf ON sf.id = e.src_file_id
             LEFT JOIN symbols ss ON ss.id = e.src_symbol_id
             LEFT JOIN files df ON df.id = e.dst_file_id
             LEFT JOIN symbols ds ON ds.id = e.dst_symbol_id
             WHERE e.src_file_id = ?1 AND e.kind = 'includes_file'
             ORDER BY e.line ASC, e.id ASC",
        )?;
        let rows = stmt.query_map(params![file_id], map_edge_row)?;
        rows.collect::<rusqlite::Result<Vec<_>>>()
            .map_err(Into::into)
    }

    pub fn symbol_hotspots(
        &self,
        lang: Option<Language>,
        sort_by: HotspotSort,
        limit: usize,
    ) -> Result<Vec<HotspotRecord>> {
        let order_clause = match sort_by {
            HotspotSort::Score => {
                "score DESC, fi_cnt DESC, fo_cnt DESC, line_span DESC, f.path ASC, s.start_line ASC"
            }
            HotspotSort::FanIn => "fi_cnt DESC, score DESC, f.path ASC, s.start_line ASC",
            HotspotSort::FanOut => "fo_cnt DESC, score DESC, f.path ASC, s.start_line ASC",
            HotspotSort::Size => "line_span DESC, score DESC, f.path ASC, s.start_line ASC",
        };
        let sql = format!(
            "WITH fan_in AS (
                 SELECT dst_symbol_id AS sym_id,
                        COUNT(DISTINCT COALESCE(src_symbol_id, -src_file_id)) AS cnt
                 FROM edges
                 WHERE dst_symbol_id IS NOT NULL
                   AND kind IN ('calls', 'reads_uniform')
                   AND confidence IN ('exact', 'local')
                   AND (src_symbol_id IS NULL OR src_symbol_id != dst_symbol_id)
                 GROUP BY dst_symbol_id
             ),
             fan_out AS (
                 SELECT src_symbol_id AS sym_id,
                        COUNT(DISTINCT COALESCE(CAST(dst_symbol_id AS TEXT), 'n:' || dst_name)) AS cnt
                 FROM edges
                 WHERE src_symbol_id IS NOT NULL
                   AND kind IN ('calls', 'reads_uniform')
                   AND (dst_symbol_id IS NULL OR dst_symbol_id != src_symbol_id)
                 GROUP BY src_symbol_id
             )
             SELECT s.id, s.file_id, f.path, f.language, s.parent_id, s.kind, s.name,
                    s.qualified_name, s.signature, s.doc, s.start_line, s.end_line, s.is_declaration,
                    COALESCE(fi.cnt, 0) AS fi_cnt,
                    COALESCE(fo.cnt, 0) AS fo_cnt,
                    MAX(1, s.end_line - s.start_line + 1) AS line_span,
                    (COALESCE(fi.cnt, 0) * 3 + COALESCE(fo.cnt, 0) * 2 + (MAX(1, s.end_line - s.start_line + 1) / 15)) AS score
             FROM symbols s
             JOIN files f ON f.id = s.file_id
             LEFT JOIN fan_in fi ON fi.sym_id = s.id
             LEFT JOIN fan_out fo ON fo.sym_id = s.id
             WHERE s.kind IN ('fn', 'method', 'shader')
               AND s.is_declaration = 0
               AND (?1 IS NULL OR f.language = ?1)
             ORDER BY {order_clause}
             LIMIT ?2"
        );
        let lang_str = lang.map(|l| l.as_str().to_string());
        let mut stmt = self.conn.prepare(&sql)?;
        let rows = stmt.query_map(params![lang_str, limit as i64], |row| {
            Ok(HotspotRecord {
                symbol: map_symbol_row(row)?,
                fan_in: row.get::<_, i64>(13)? as usize,
                fan_out: row.get::<_, i64>(14)? as usize,
                lines: row.get::<_, i64>(15)? as u32,
                score: row.get::<_, i64>(16)? as u64,
            })
        })?;
        rows.collect::<rusqlite::Result<Vec<_>>>()
            .map_err(Into::into)
    }

    pub fn file_hotspots(
        &self,
        lang: Option<Language>,
        limit: usize,
    ) -> Result<Vec<FileHotspotRecord>> {
        let lang_str = lang.map(|l| l.as_str().to_string());
        let mut stmt = self.conn.prepare(
            "WITH sym_counts AS (
                 SELECT file_id, COUNT(*) AS cnt FROM symbols GROUP BY file_id
             ),
             edge_counts AS (
                 SELECT src_file_id AS file_id, COUNT(*) AS cnt FROM edges GROUP BY src_file_id
             )
             SELECT f.path, f.language, f.line_count,
                    COALESCE(sc.cnt, 0) AS symbol_cnt,
                    COALESCE(ec.cnt, 0) AS edge_cnt
             FROM files f
             LEFT JOIN sym_counts sc ON sc.file_id = f.id
             LEFT JOIN edge_counts ec ON ec.file_id = f.id
             WHERE (?1 IS NULL OR f.language = ?1)
             ORDER BY f.line_count DESC, edge_cnt DESC, f.path ASC
             LIMIT ?2",
        )?;
        let rows = stmt.query_map(params![lang_str, limit as i64], |row| {
            Ok(FileHotspotRecord {
                path: row.get(0)?,
                language: row.get(1)?,
                line_count: row.get(2)?,
                symbol_count: row.get::<_, i64>(3)? as usize,
                edge_count: row.get::<_, i64>(4)? as usize,
            })
        })?;
        rows.collect::<rusqlite::Result<Vec<_>>>()
            .map_err(Into::into)
    }

    pub fn all_symbols(&self) -> Result<Vec<SymbolRecord>> {
        let mut stmt = self.conn.prepare(
            "SELECT s.id, s.file_id, f.path, f.language, s.parent_id, s.kind, s.name,
                    s.qualified_name, s.signature, s.doc, s.start_line, s.end_line, s.is_declaration
             FROM symbols s
             JOIN files f ON f.id = s.file_id
             ORDER BY f.path ASC, s.start_line ASC, s.id ASC",
        )?;
        let rows = stmt.query_map([], map_symbol_row)?;
        rows.collect::<rusqlite::Result<Vec<_>>>()
            .map_err(Into::into)
    }

    /// Read transaction giving several queries one consistent view of the index while another
    /// process rescans. Released on drop.
    pub fn read_snapshot(&self) -> Result<rusqlite::Transaction<'_>> {
        Ok(self.conn.unchecked_transaction()?)
    }

    pub fn all_edges_compact(&self) -> Result<Vec<CompactEdge>> {
        let mut stmt = self.conn.prepare(
            "SELECT src_file_id, src_symbol_id, dst_symbol_id, dst_file_id, dst_name, kind, line, confidence
             FROM edges
             ORDER BY id ASC",
        )?;
        let rows = stmt.query_map([], |row| {
            let kind_str: String = row.get(5)?;
            let conf_str: String = row.get(7)?;
            Ok(CompactEdge {
                src_file_id: row.get(0)?,
                src_symbol_id: row.get(1)?,
                dst_symbol_id: row.get(2)?,
                dst_file_id: row.get(3)?,
                dst_name: row.get(4)?,
                kind: EdgeKind::from_str_db(&kind_str),
                line: row.get(6)?,
                confidence: Confidence::from_str_db(&conf_str),
            })
        })?;
        rows.collect::<rusqlite::Result<Vec<_>>>()
            .map_err(Into::into)
    }
}

fn current_schema_version(conn: &Connection) -> Result<Option<String>> {
    let has_meta: bool = conn.query_row(
        "SELECT EXISTS(SELECT 1 FROM sqlite_master WHERE type = 'table' AND name = 'meta')",
        [],
        |r| r.get(0),
    )?;
    if !has_meta {
        return Ok(None);
    }
    conn.query_row(
        "SELECT value FROM meta WHERE key = 'schema_version'",
        [],
        |r| r.get(0),
    )
    .optional()
    .map_err(Into::into)
}

fn schema_is_current(conn: &Connection) -> Result<bool> {
    Ok(current_schema_version(conn)?.as_deref() == Some(SCHEMA_VERSION))
}

fn ensure_schema_not_newer(conn: &Connection) -> Result<()> {
    // Guard against a long-lived older process (e.g. an MCP server started before
    // a binary upgrade) writing into a DB that was migrated to a newer schema by
    // another cairn invocation.
    if let Some(v_str) = current_schema_version(conn)?
        && let Ok(v_num) = v_str.parse::<u32>()
        && v_num > SCHEMA_VERSION_NUM
    {
        bail!(
            "index database was upgraded to schema version {v_num} (this cairn supports up to v{SCHEMA_VERSION_NUM}); restart this process"
        );
    }
    Ok(())
}

fn table_has_column(conn: &Connection, table: &str, column: &str) -> Result<bool> {
    let exists: bool = conn.query_row(
        "SELECT EXISTS(SELECT 1 FROM pragma_table_info(?1) WHERE name = ?2)",
        params![table, column],
        |r| r.get(0),
    )?;
    Ok(exists)
}

fn ensure_safe_directory(dir: &Path) -> Result<()> {
    // Reject a symlink at `dir` itself (e.g. a planted `.cairn` or `cairn` symlink),
    // while allowing OS-level symlinks in ancestor paths like `/home -> var/home`
    // (Fedora Atomic) or `/var -> /private/var` (macOS).
    if let Ok(meta) = std::fs::symlink_metadata(dir) {
        if meta.file_type().is_symlink() {
            bail!("refusing to use symlink directory: {}", dir.display());
        }
        if !meta.is_dir() {
            bail!("database parent path is not a directory: {}", dir.display());
        }
    } else {
        std::fs::create_dir_all(dir)
            .with_context(|| format!("failed to create db directory {}", dir.display()))?;
        let meta = std::fs::symlink_metadata(dir)
            .with_context(|| format!("failed to stat db directory {}", dir.display()))?;
        if meta.file_type().is_symlink() || !meta.is_dir() {
            bail!("refusing to use symlink directory: {}", dir.display());
        }
    }

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        if let Ok(default_dir) = resolve_cache_dir()
            && dir == default_dir
        {
            std::fs::set_permissions(dir, std::fs::Permissions::from_mode(0o700))
                .with_context(|| format!("failed to secure permissions on {}", dir.display()))?;
            let meta = std::fs::symlink_metadata(dir)?;
            if meta.permissions().mode() & 0o077 != 0 {
                bail!("cache directory permissions are too permissive: {}", dir.display());
            }
        }
    }

    Ok(())
}

fn remove_file_in_tx(tx: &Transaction<'_>, path: &str) -> Result<()> {
    tx.execute(
        "DELETE FROM symbols_fts
         WHERE rowid IN (
             SELECT s.id FROM symbols s
             JOIN files f ON f.id = s.file_id
             WHERE f.path = ?1
         )",
        params![path],
    )?;
    tx.execute("DELETE FROM files WHERE path = ?1", params![path])?;
    Ok(())
}

fn replace_file_in_tx(
    tx: &Transaction<'_>,
    path: &str,
    lang: Language,
    mtime_ns: i64,
    size_bytes: i64,
    line_count: u32,
    extracted: &ExtractedFile,
) -> Result<i64> {
    remove_file_in_tx(tx, path)?;

    tx.execute(
        "INSERT INTO files(path, language, mtime_ns, size_bytes, line_count)
         VALUES (?1, ?2, ?3, ?4, ?5)",
        params![path, lang.as_str(), mtime_ns, size_bytes, line_count],
    )?;
    let file_id = tx.last_insert_rowid();

    let mut sym_ids: Vec<i64> = Vec::with_capacity(extracted.symbols.len());
    {
        let mut ins_sym = tx.prepare(
            "INSERT INTO symbols(file_id, parent_id, kind, name, qualified_name, signature, doc, start_line, end_line, is_declaration)
             VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10)",
        )?;
        let mut ins_fts = tx.prepare(
            "INSERT INTO symbols_fts(rowid, symbol_id, name, qualified_name, signature, doc, file_path)
             VALUES (?1, ?1, ?2, ?3, ?4, ?5, ?6)",
        )?;

        for sym in &extracted.symbols {
            let parent_id = sym
                .parent_index
                .and_then(|idx| sym_ids.get(idx).copied());
            ins_sym.execute(params![
                file_id,
                parent_id,
                sym.kind.as_str(),
                sym.name,
                sym.qualified_name,
                sym.signature,
                sym.doc,
                sym.start_line,
                sym.end_line,
                i64::from(sym.is_declaration),
            ])?;
            let sym_id = tx.last_insert_rowid();
            sym_ids.push(sym_id);

            ins_fts.execute(params![
                sym_id,
                sym.name,
                sym.qualified_name,
                sym.signature,
                sym.doc,
                path,
            ])?;
        }
    }

    {
        let mut ins_edge = tx.prepare(
            "INSERT INTO edges(src_file_id, src_symbol_id, dst_symbol_id, dst_file_id, dst_name, kind, line, confidence, receiver)
             VALUES (?1, ?2, NULL, NULL, ?3, ?4, ?5, 'unresolved', ?6)",
        )?;
        for edge in &extracted.edges {
            let src_symbol_id = edge
                .src_symbol_index
                .and_then(|idx| sym_ids.get(idx).copied());
            ins_edge.execute(params![
                file_id,
                src_symbol_id,
                edge.dst_name,
                edge.kind.as_str(),
                edge.line,
                edge.receiver,
            ])?;
        }
    }

    {
        let mut ins_type =
            tx.prepare("INSERT OR IGNORE INTO types(file_id, name, type) VALUES (?1, ?2, ?3)")?;
        for (name, ty) in &extracted.types {
            ins_type.execute(params![file_id, name, ty])?;
        }
    }

    Ok(file_id)
}

struct EdgeToResolve {
    id: i64,
    src_file_id: i64,
    dst_name: String,
    kind: EdgeKind,
    receiver: Option<String>,
    old_sym: Option<i64>,
    old_file: Option<i64>,
    old_conf: Confidence,
}

fn resolve_single_edge(
    edge: &EdgeToResolve,
    file_info_by_id: &HashMap<i64, (String, String)>,
    file_by_path: &HashMap<String, i64>,
    suffix_index: &HashMap<String, Option<i64>>,
    python_modules: &PythonModules,
    receivers: &Receivers,
    by_qualified: &HashMap<String, Vec<SymLookupEntry>>,
    by_name: &HashMap<String, Vec<SymLookupEntry>>,
) -> Result<Option<Link>> {
    let Some((src_path, src_lang)) = file_info_by_id.get(&edge.src_file_id) else {
        return Ok(None);
    };

    let resolved = match edge.kind {
        EdgeKind::IncludesFile => {
            if matches!(src_lang.as_str(), "javascript" | "typescript") {
                let Some(normalized) = resolve_relative_path_checked(src_path, &edge.dst_name)
                else {
                    return Ok(Some((None, None, Confidence::Unresolved)));
                };
                match resolve_js_module(&normalized, src_lang, file_by_path) {
                    Some(fid) => (None, Some(fid), Confidence::Exact),
                    None => (None, None, Confidence::Unresolved),
                }
            } else {
                let normalized = resolve_relative_path(src_path, &edge.dst_name);
                if let Some(&fid) = file_by_path.get(&normalized) {
                    (None, Some(fid), Confidence::Exact)
                } else {
                    let norm_dst = edge.dst_name.replace('\\', "/");
                    let suffix = norm_dst.trim_start_matches("./");
                    match suffix_index.get(suffix) {
                        Some(&Some(fid)) => (None, Some(fid), Confidence::Exact),
                        _ => (None, None, Confidence::Unresolved),
                    }
                }
            }
        }
        EdgeKind::Calls | EdgeKind::ReadsUniform => {
            let by_name_only = resolve_callable(
                edge.src_file_id,
                src_path,
                src_lang,
                &edge.dst_name,
                by_qualified,
                by_name,
            );
            match edge.receiver.as_deref() {
                None => by_name_only,
                Some(receiver) if src_lang != "python" => {
                    receivers.resolve(edge.src_file_id, &edge.dst_name, receiver, by_name_only)?
                }
                Some(receiver) => {
                    let homonyms = by_name.get(&edge.dst_name).map_or(&[][..], Vec::as_slice);
                    resolve_python_receiver(
                        edge,
                        receiver,
                        src_path,
                        python_modules,
                        homonyms,
                        by_name_only,
                    )
                }
            }
        }
        EdgeKind::Imports | EdgeKind::UsesType => {
            if edge.kind == EdgeKind::Imports
                && matches!(src_lang.as_str(), "javascript" | "typescript")
            {
                return Ok(Some((None, None, Confidence::Unresolved)));
            }
            if let Some(cands) = by_qualified.get(&edge.dst_name) {
                let compat: Vec<&SymLookupEntry> = cands
                    .iter()
                    .filter(|c| languages_compatible(src_lang, &c.language))
                    .collect();
                if compat.len() == 1 {
                    (Some(compat[0].id), None, Confidence::Exact)
                } else {
                    (None, None, Confidence::Unresolved)
                }
            } else {
                (None, None, Confidence::Unresolved)
            }
        }
    };

    Ok(Some(resolved))
}

fn is_import_receiver(receiver: &str) -> bool {
    !receiver.starts_with(['?', '@'])
}

/// Links a Python call using what it is made on (see `ExtractedEdge::receiver`). `by_name_only`
/// is the link its name alone would give: kept as a guess when the receiver proves nothing.
fn resolve_python_receiver(
    edge: &EdgeToResolve,
    receiver: &str,
    src_path: &str,
    modules: &PythonModules,
    homonyms: &[SymLookupEntry],
    by_name_only: Link,
) -> Link {
    let guess = match by_name_only {
        (Some(id), file, _) => (Some(id), file, Confidence::Ambiguous),
        unresolved => unresolved,
    };
    // Symbols called `name`, or `Owner::name` when the call goes through a class.
    let named = |owner: Option<&str>| -> Vec<&SymLookupEntry> {
        let qualified = owner.map(|o| format!("{o}::{}", edge.dst_name));
        let wanted = qualified.as_deref().unwrap_or(&edge.dst_name);
        homonyms
            .iter()
            .filter(|s| s.language == "python" && s.qualified_name == wanted)
            .collect()
    };
    let link = |found: &[&SymLookupEntry]| match found {
        [] => None,
        [only] => Some((Some(only.id), None, Confidence::Exact)),
        [first, ..] => Some((Some(first.id), None, Confidence::Ambiguous)),
    };

    if let Some(class) = receiver.strip_prefix('@') {
        let mut found = named(Some(class));
        found.retain(|s| s.file_id == edge.src_file_id);
        return link(&found).unwrap_or(guess);
    }
    if !is_import_receiver(receiver) {
        return guess;
    }

    let resolve_import = |import: &str| {
        let Some(target) = modules.locate(import, src_path) else {
            return (None, None, Confidence::External);
        };
        if !target.certain {
            return guess;
        }
        let found = named(target.owner);
        for file in target.files {
            let here: Vec<_> = found.iter().copied().filter(|s| s.file_id == *file).collect();
            if let Some(linked) = link(&here) {
                return linked;
            }
        }
        // `from pkg import Motion`, when `pkg/__init__.py` takes it from `pkg/motion.py`.
        if let Some(dir) = &target.package_dir {
            let below: Vec<_> = found
                .iter()
                .copied()
                .filter(|s| is_inside(&s.file_path, dir))
                .collect();
            if let Some(linked) = link(&below) {
                return linked;
            }
        }
        guess
    };
    receiver
        .split('|')
        .map(resolve_import)
        .min_by_key(|(_, _, confidence)| match confidence {
            Confidence::Exact | Confidence::Local => 0,
            Confidence::Ambiguous => 1,
            Confidence::Unresolved => 2,
            Confidence::External => 3,
        })
        .unwrap_or(guess)
}

fn load_all_files_maps(
    tx: &Transaction<'_>,
) -> Result<(
    HashMap<String, i64>,
    HashMap<i64, (String, String)>,
    HashMap<String, Option<i64>>,
)> {
    let mut file_by_path: HashMap<String, i64> = HashMap::new();
    let mut file_info_by_id: HashMap<i64, (String, String)> = HashMap::new();
    let mut suffix_index: HashMap<String, Option<i64>> = HashMap::new();
    let mut stmt = tx.prepare("SELECT id, path, language FROM files")?;
    let rows = stmt.query_map([], |row| {
        Ok((
            row.get::<_, i64>(0)?,
            row.get::<_, String>(1)?,
            row.get::<_, String>(2)?,
        ))
    })?;
    for row in rows {
        let (id, path, lang) = row?;
        // Index every slash-delimited suffix so `#include "sub/foo.hpp"` resolves in O(1).
        insert_path_suffixes(&mut suffix_index, &path, id);
        file_by_path.insert(path.clone(), id);
        file_info_by_id.insert(id, (path, lang));
    }
    Ok((file_by_path, file_info_by_id, suffix_index))
}

fn insert_path_suffixes(index: &mut HashMap<String, Option<i64>>, path: &str, id: i64) {
    let mut start = 0usize;
    loop {
        let suffix = &path[start..];
        if !suffix.is_empty() {
            match index.get_mut(suffix) {
                Some(entry) => {
                    if *entry != Some(id) {
                        *entry = None;
                    }
                }
                None => {
                    index.insert(suffix.to_string(), Some(id));
                }
            }
        }
        match path[start..].find('/') {
            Some(rel) => start += rel + 1,
            None => break,
        }
    }
}

fn insert_qname_and_suffixes(set: &mut HashSet<String>, qname: &str) {
    set.insert(qname.to_string());
    let mut rest = qname;
    while let Some((_, tail)) = rest.split_once("::") {
        if tail.is_empty() {
            break;
        }
        set.insert(tail.to_string());
        rest = tail;
    }
}

/// Last names of the declarations of a file that `new` adds, removes, or gives another type, with
/// the marks of `declaration_marks`.
fn changed_declarations(
    tx: &Transaction<'_>,
    path: &str,
    new: &ExtractedFile,
) -> Result<HashSet<String>> {
    let mut count: HashMap<(String, String), i32> = HashMap::new();
    let mut symbols = tx.prepare(
        "SELECT s.qualified_name, s.kind || s.is_declaration FROM symbols s
         JOIN files f ON f.id = s.file_id WHERE f.path = ?1",
    )?;
    let mut types = tx.prepare(
        "SELECT t.name, t.type FROM types t JOIN files f ON f.id = t.file_id WHERE f.path = ?1",
    )?;
    for stmt in [&mut symbols, &mut types] {
        for old in stmt.query_map(params![path], |r| Ok((r.get(0)?, r.get(1)?)))? {
            *count.entry(old?).or_default() -= 1;
        }
    }
    for symbol in &new.symbols {
        let kind = format!("{}{}", symbol.kind.as_str(), symbol.is_declaration as i64);
        *count.entry((symbol.qualified_name.clone(), kind)).or_default() += 1;
    }
    for declaration in &new.types {
        *count.entry(declaration.clone()).or_default() += 1;
    }
    let mut changed = HashSet::new();
    let mut inside = tx.prepare(
        "SELECT DISTINCT s.name FROM symbols s JOIN files f ON f.id = s.file_id
         WHERE s.qualified_name >= ?1 AND s.qualified_name < ?2 AND f.language = 'cpp'",
    )?;
    for ((name, kind), _) in count.iter().filter(|(_, n)| **n != 0) {
        changed.extend(declaration_marks(name).map(str::to_string));
        match kind.trim_end_matches(['0', '1']) {
            // `namespace a::b` also makes a namespace of `a`.
            "mod" => changed.extend(names_in(name).map(str::to_string)),
            // C++: whether `Motion::at` is a method depends on what `Motion` is.
            "class" | "struct" => {
                let range = params![format!("{name}::"), format!("{name}:;")];
                for name in inside.query_map(range, |r| r.get(0))? {
                    changed.insert(name?);
                }
            }
            _ => {}
        }
    }
    Ok(changed)
}

#[allow(clippy::too_many_arguments)]
fn resolve_edges_incremental_in_tx(
    tx: &Transaction<'_>,
    updated_file_ids: &[i64],
    dirty_symbol_names: &HashSet<String>,
    lookup_names: &HashSet<String>,
    changed_names: &HashSet<String>,
    unlinked_edges: &[i64],
    had_path_changes: bool,
    had_module_changes: bool,
    had_layout_changes: bool,
) -> Result<()> {
    tx.execute_batch(
        "CREATE TEMP TABLE IF NOT EXISTS _cairn_updated_files (file_id INTEGER PRIMARY KEY);
         CREATE TEMP TABLE IF NOT EXISTS _cairn_dirty_syms (name TEXT PRIMARY KEY);
         CREATE TEMP TABLE IF NOT EXISTS _cairn_lookup_names (name TEXT PRIMARY KEY);
         CREATE TEMP TABLE IF NOT EXISTS _cairn_dirty_receivers (edge_id INTEGER PRIMARY KEY);
         DELETE FROM _cairn_updated_files;
         DELETE FROM _cairn_dirty_syms;
         DELETE FROM _cairn_lookup_names;
         DELETE FROM _cairn_dirty_receivers;",
    )?;

    {
        let mut ins = tx.prepare("INSERT OR IGNORE INTO _cairn_updated_files(file_id) VALUES (?1)")?;
        for &fid in updated_file_ids {
            ins.execute(params![fid])?;
        }
    }
    {
        let mut ins = tx.prepare("INSERT OR IGNORE INTO _cairn_dirty_syms(name) VALUES (?1)")?;
        for name in dirty_symbol_names {
            ins.execute(params![name])?;
        }
    }
    {
        let mut ins = tx.prepare("INSERT OR IGNORE INTO _cairn_lookup_names(name) VALUES (?1)")?;
        for name in lookup_names {
            ins.execute(params![name])?;
        }
    }
    // Calls whose receiver is worth another look: it goes through a declaration that changed, or
    // through an import that may now lead inside or outside the repository.
    {
        let mut ins =
            tx.prepare("INSERT OR IGNORE INTO _cairn_dirty_receivers(edge_id) VALUES (?1)")?;
        for id in unlinked_edges {
            ins.execute(params![id])?;
        }
        let mut stmt = tx.prepare(
            "SELECT e.id, e.receiver, e.dst_name,
                    f.language IN ('cpp', 'javascript', 'typescript')
             FROM edges e JOIN files f ON f.id = e.src_file_id
             WHERE e.receiver IS NOT NULL AND e.receiver != '?' AND ?1
             ORDER BY e.receiver, e.dst_name",
        )?;
        let had_class_changes = changed_names.contains("^");
        let may_change = had_layout_changes || had_module_changes || !changed_names.is_empty();
        let mut rows = stmt.query(params![may_change])?;
        let mut last: Option<(String, String, bool, bool)> = None;
        while let Some(row) = rows.next()? {
            let id: i64 = row.get(0)?;
            let receiver = row.get_ref(1)?.as_str()?;
            let dst_name = row.get_ref(2)?.as_str()?;
            // Languages whose classes are followed.
            let has_classes: bool = row.get(3)?;
            let is_dirty = match &last {
                Some((r, d, had_classes, is_dirty))
                    if r == receiver && d == dst_name && *had_classes == has_classes =>
                {
                    *is_dirty
                }
                _ => {
                    let is_dirty = had_layout_changes
                        || has_classes && had_class_changes
                        || had_module_changes && !receiver.starts_with('@')
                        || names_in(receiver)
                            .chain(names_in(dst_name))
                            .any(|n| changed_names.contains(n));
                    last = Some((receiver.to_string(), dst_name.to_string(), has_classes, is_dirty));
                    is_dirty
                }
            };
            if is_dirty {
                ins.execute(params![id])?;
            }
        }
    }

    let mut seen_edge_ids: HashSet<i64> = HashSet::new();
    let mut affected_edges: Vec<EdgeToResolve> = Vec::new();
    let mut has_include_edges = false;
    let mut has_receivers = false;

    let mut push_edge_rows = |sql: &str| -> Result<()> {
        let mut stmt = tx.prepare(sql)?;
        let rows = stmt.query_map([], |row| {
            Ok((
                row.get::<_, i64>(0)?,
                row.get::<_, i64>(1)?,
                row.get::<_, String>(2)?,
                row.get::<_, String>(3)?,
                row.get::<_, Option<i64>>(4)?,
                row.get::<_, Option<i64>>(5)?,
                row.get::<_, String>(6)?,
                row.get::<_, Option<String>>(7)?,
            ))
        })?;
        for row in rows {
            let (id, src_file_id, dst_name, kind_str, old_sym, old_file, old_conf_str, receiver) =
                row?;
            if seen_edge_ids.insert(id) {
                let kind = EdgeKind::from_str_db(&kind_str);
                if kind == EdgeKind::IncludesFile {
                    has_include_edges = true;
                }
                has_receivers |= receiver.as_deref().is_some_and(|r| r != "?");
                affected_edges.push(EdgeToResolve {
                    id,
                    src_file_id,
                    dst_name,
                    kind,
                    receiver,
                    old_sym,
                    old_file,
                    old_conf: Confidence::from_str_db(&old_conf_str),
                });
            }
        }
        Ok(())
    };

    if !updated_file_ids.is_empty() {
        push_edge_rows(
            "SELECT id, src_file_id, dst_name, kind, dst_symbol_id, dst_file_id, confidence, receiver
             FROM edges
             WHERE src_file_id IN (SELECT file_id FROM _cairn_updated_files)",
        )?;
    }
    if !dirty_symbol_names.is_empty() {
        push_edge_rows(
            "SELECT id, src_file_id, dst_name, kind, dst_symbol_id, dst_file_id, confidence, receiver
             FROM edges
             WHERE dst_name IN (SELECT name FROM _cairn_dirty_syms)",
        )?;
    }
    if had_path_changes {
        push_edge_rows(
            "SELECT id, src_file_id, dst_name, kind, dst_symbol_id, dst_file_id, confidence, receiver
             FROM edges
             WHERE kind = 'includes_file'",
        )?;
    } else if !updated_file_ids.is_empty() {
        // Re-link any include edge whose target file row was replaced (ON DELETE SET NULL),
        // without re-evaluating permanently unresolved external/generated headers.
        push_edge_rows(
            "SELECT id, src_file_id, dst_name, kind, dst_symbol_id, dst_file_id, confidence, receiver
             FROM edges
             WHERE kind = 'includes_file' AND dst_file_id IS NULL AND confidence != 'unresolved'",
        )?;
    }

    push_edge_rows(
        "SELECT id, src_file_id, dst_name, kind, dst_symbol_id, dst_file_id, confidence, receiver
         FROM edges
         WHERE id IN (SELECT edge_id FROM _cairn_dirty_receivers)",
    )?;

    if !affected_edges.is_empty() {
        // Every symbol that these calls may lead to.
        {
            let mut ins =
                tx.prepare("INSERT OR IGNORE INTO _cairn_lookup_names(name) VALUES (?1)")?;
            for edge in affected_edges.iter().filter(|e| e.receiver.is_some()) {
                ins.execute(params![edge.dst_name])?;
                if let Some((_, member)) = edge.dst_name.rsplit_once("::") {
                    ins.execute(params![member])?;
                }
            }
        }
        let needs_all_files = has_include_edges || has_receivers;
        let (file_by_path, file_info_by_id, suffix_index) = if needs_all_files {
            load_all_files_maps(tx)?
        } else {
            let mut info: HashMap<i64, (String, String)> = HashMap::new();
            let mut stmt = tx.prepare("SELECT path, language FROM files WHERE id = ?1")?;
            let unique_src: HashSet<i64> = affected_edges.iter().map(|e| e.src_file_id).collect();
            for fid in unique_src {
                if let Some((path, lang)) = stmt
                    .query_row(params![fid], |r| {
                        Ok((r.get::<_, String>(0)?, r.get::<_, String>(1)?))
                    })
                    .optional()?
                {
                    info.insert(fid, (path, lang));
                }
            }
            (HashMap::new(), info, HashMap::new())
        };
        let python_modules =
            PythonModules::build(file_by_path.iter().map(|(p, &id)| (p.as_str(), id)));
        let receivers = Receivers::new(tx, &file_by_path, &file_info_by_id)?;

        let mut by_qualified: HashMap<String, Vec<SymLookupEntry>> = HashMap::new();
        let mut by_name: HashMap<String, Vec<SymLookupEntry>> = HashMap::new();
        if !lookup_names.is_empty() || has_receivers {
            let mut stmt = tx.prepare(
                "SELECT s.id, s.file_id, f.path, f.language, s.name, s.qualified_name, s.is_declaration,
                        s.kind = 'mod' AND f.language = 'rust'
                 FROM symbols s
                 JOIN files f ON f.id = s.file_id
                 WHERE s.name IN (SELECT name FROM _cairn_lookup_names)
                    OR s.qualified_name IN (SELECT name FROM _cairn_lookup_names)
                 ORDER BY f.path ASC, s.id ASC",
            )?;
            let rows = stmt.query_map([], |row| {
                Ok((
                    row.get::<_, i64>(0)?,
                    row.get::<_, i64>(1)?,
                    row.get::<_, String>(2)?,
                    row.get::<_, String>(3)?,
                    row.get::<_, String>(4)?,
                    row.get::<_, String>(5)?,
                    row.get::<_, i64>(6)? != 0,
                    row.get::<_, bool>(7)?,
                ))
            })?;
            for row in rows {
                let (id, file_id, file_path, language, name, qualified_name, is_declaration, is_module) =
                    row?;
                by_qualified
                    .entry(qualified_name.clone())
                    .or_default()
                    .push(SymLookupEntry {
                        id,
                        file_id,
                        file_path: file_path.clone(),
                        language: language.clone(),
                        qualified_name: qualified_name.clone(),
                        is_declaration,
                        is_module,
                    });
                by_name.entry(name).or_default().push(SymLookupEntry {
                    id,
                    file_id,
                    file_path,
                    language,
                    qualified_name,
                    is_declaration,
                    is_module,
                });
            }
        }

        let mut upd = tx.prepare(
            "UPDATE edges SET dst_symbol_id = ?1, dst_file_id = ?2, confidence = ?3 WHERE id = ?4",
        )?;
        for edge in &affected_edges {
            if let Some((new_sym, new_file, new_conf)) = resolve_single_edge(
                edge,
                &file_info_by_id,
                &file_by_path,
                &suffix_index,
                &python_modules,
                &receivers,
                &by_qualified,
                &by_name,
            )? && (new_sym, new_file, new_conf) != (edge.old_sym, edge.old_file, edge.old_conf)
            {
                upd.execute(params![new_sym, new_file, new_conf.as_str(), edge.id])?;
            }
        }
    }

    tx.execute_batch(
        "DELETE FROM _cairn_updated_files;
         DELETE FROM _cairn_dirty_syms;
         DELETE FROM _cairn_lookup_names;
         DELETE FROM _cairn_dirty_receivers;",
    )?;
    Ok(())
}

fn resolve_edges_in_tx(tx: &Transaction<'_>) -> Result<()> {
    let (file_by_path, file_info_by_id, suffix_index) = load_all_files_maps(tx)?;
    let python_modules = PythonModules::build(file_by_path.iter().map(|(p, &id)| (p.as_str(), id)));
    let receivers = Receivers::new(tx, &file_by_path, &file_info_by_id)?;

    let mut by_qualified: HashMap<String, Vec<SymLookupEntry>> = HashMap::new();
    let mut by_name: HashMap<String, Vec<SymLookupEntry>> = HashMap::new();
    {
        let mut stmt = tx.prepare(
            "SELECT s.id, s.file_id, f.path, f.language, s.name, s.qualified_name, s.is_declaration,
                        s.kind = 'mod' AND f.language = 'rust'
             FROM symbols s
             JOIN files f ON f.id = s.file_id
             ORDER BY f.path ASC, s.id ASC",
        )?;
        let rows = stmt.query_map([], |row| {
            Ok((
                row.get::<_, i64>(0)?,
                row.get::<_, i64>(1)?,
                row.get::<_, String>(2)?,
                row.get::<_, String>(3)?,
                row.get::<_, String>(4)?,
                row.get::<_, String>(5)?,
                row.get::<_, i64>(6)? != 0,
                row.get::<_, bool>(7)?,
            ))
        })?;
        for row in rows {
            let (id, file_id, file_path, language, name, qualified_name, is_declaration, is_module) =
                row?;
            by_qualified
                .entry(qualified_name.clone())
                .or_default()
                .push(SymLookupEntry {
                    id,
                    file_id,
                    file_path: file_path.clone(),
                    language: language.clone(),
                    qualified_name: qualified_name.clone(),
                    is_declaration,
                    is_module,
                });
            by_name.entry(name).or_default().push(SymLookupEntry {
                id,
                file_id,
                file_path,
                language,
                qualified_name,
                is_declaration,
                is_module,
            });
        }
    }

    let mut updates: Vec<(i64, Option<i64>, Option<i64>, Confidence)> = Vec::new();
    {
        let mut stmt = tx.prepare(
            "SELECT id, src_file_id, dst_name, kind, dst_symbol_id, dst_file_id, confidence, receiver
             FROM edges",
        )?;
        let rows = stmt.query_map([], |row| {
            Ok((
                row.get::<_, i64>(0)?,
                row.get::<_, i64>(1)?,
                row.get::<_, String>(2)?,
                row.get::<_, String>(3)?,
                row.get::<_, Option<i64>>(4)?,
                row.get::<_, Option<i64>>(5)?,
                row.get::<_, String>(6)?,
                row.get::<_, Option<String>>(7)?,
            ))
        })?;

        for row in rows {
            let (
                edge_id,
                src_file_id,
                dst_name,
                kind_str,
                old_sym,
                old_file,
                old_conf_str,
                receiver,
            ) = row?;
            let edge = EdgeToResolve {
                id: edge_id,
                src_file_id,
                dst_name,
                kind: EdgeKind::from_str_db(&kind_str),
                receiver,
                old_sym,
                old_file,
                old_conf: Confidence::from_str_db(&old_conf_str),
            };
            if let Some((new_sym, new_file, new_conf)) = resolve_single_edge(
                &edge,
                &file_info_by_id,
                &file_by_path,
                &suffix_index,
                &python_modules,
                &receivers,
                &by_qualified,
                &by_name,
            )? && (new_sym, new_file, new_conf) != (edge.old_sym, edge.old_file, edge.old_conf)
            {
                updates.push((edge_id, new_sym, new_file, new_conf));
            }
        }
    }

    if !updates.is_empty() {
        let mut upd = tx.prepare(
            "UPDATE edges SET dst_symbol_id = ?1, dst_file_id = ?2, confidence = ?3 WHERE id = ?4",
        )?;
        for (edge_id, dst_sym_id, dst_file_id, conf) in updates {
            upd.execute(params![dst_sym_id, dst_file_id, conf.as_str(), edge_id])?;
        }
    }

    Ok(())
}

fn map_symbol_row(row: &rusqlite::Row<'_>) -> rusqlite::Result<SymbolRecord> {
    let kind_str: String = row.get(5)?;
    Ok(SymbolRecord {
        id: row.get(0)?,
        file_id: row.get(1)?,
        file_path: row.get(2)?,
        language: row.get(3)?,
        parent_id: row.get(4)?,
        kind: SymbolKind::from_str_db(&kind_str),
        name: row.get(6)?,
        qualified_name: row.get(7)?,
        signature: row.get(8)?,
        doc: row.get(9)?,
        start_line: row.get(10)?,
        end_line: row.get(11)?,
        is_declaration: row.get::<_, i64>(12)? != 0,
    })
}

fn map_edge_row(row: &rusqlite::Row<'_>) -> rusqlite::Result<EdgeRecord> {
    let kind_str: String = row.get(8)?;
    let conf_str: String = row.get(10)?;
    Ok(EdgeRecord {
        id: row.get(0)?,
        src_file_path: row.get(1)?,
        src_symbol_id: row.get(2)?,
        src_qualified_name: row.get(3)?,
        dst_symbol_id: row.get(4)?,
        dst_file_path: row.get(5)?,
        dst_qualified_name: row.get(6)?,
        dst_name: row.get(7)?,
        kind: EdgeKind::from_str_db(&kind_str),
        line: row.get(9)?,
        confidence: Confidence::from_str_db(&conf_str),
    })
}

fn escape_like(s: &str) -> String {
    s.replace('\\', "\\\\")
        .replace('%', "\\%")
        .replace('_', "\\_")
}

const MAX_FTS_TOKENS: usize = 16;

fn build_fts_query(query: &str) -> Option<String> {
    let mut seen: HashSet<&str> = HashSet::new();
    let tokens: Vec<String> = query
        .split(|c: char| !c.is_alphanumeric() && c != '_')
        .filter(|tok| !tok.is_empty() && seen.insert(*tok))
        .take(MAX_FTS_TOKENS)
        .map(|tok| format!("\"{tok}\"*"))
        .collect();
    if tokens.is_empty() {
        None
    } else {
        Some(tokens.join(" AND "))
    }
}

fn build_fts_or_query(query: &str) -> Option<String> {
    let mut raw_count = 0usize;
    let mut seen: HashSet<&str> = HashSet::new();
    let mut tokens: Vec<String> = Vec::new();
    for tok in query
        .split(|c: char| !c.is_alphanumeric() && c != '_')
        .filter(|tok| !tok.is_empty())
    {
        raw_count += 1;
        if tok.chars().count() >= 2 && seen.insert(tok) && tokens.len() < MAX_FTS_TOKENS {
            tokens.push(format!("\"{tok}\"*"));
        }
    }
    if raw_count <= 1 || tokens.is_empty() {
        None
    } else {
        Some(tokens.join(" OR "))
    }
}

pub(crate) fn parent_dir(path: &str) -> &str {
    match path.rsplit_once('/') {
        Some((dir, _)) => dir,
        None => "",
    }
}

pub(crate) fn top_dir(path: &str) -> &str {
    match path.split_once('/') {
        Some((dir, _)) => dir,
        None => "",
    }
}

pub(crate) fn resolve_relative_path(src_file_path: &str, relative: &str) -> String {
    let src_dir = parent_dir(src_file_path);
    let combined = if src_dir.is_empty() {
        relative.replace('\\', "/")
    } else {
        format!("{src_dir}/{}", relative.replace('\\', "/"))
    };

    let mut stack: Vec<&str> = Vec::new();
    for part in combined.split('/') {
        match part {
            "" | "." => {}
            ".." => {
                stack.pop();
            }
            seg => stack.push(seg),
        }
    }
    stack.join("/")
}

pub(crate) fn resolve_relative_path_checked(src_file_path: &str, relative: &str) -> Option<String> {
    let src_dir = parent_dir(src_file_path);
    let combined = if src_dir.is_empty() {
        relative.replace('\\', "/")
    } else {
        format!("{src_dir}/{}", relative.replace('\\', "/"))
    };

    let mut stack: Vec<&str> = Vec::new();
    for part in combined.split('/') {
        match part {
            "" | "." => {}
            ".." => {
                stack.pop()?;
            }
            seg => stack.push(seg),
        }
    }
    Some(stack.join("/"))
}

/// Rust, JavaScript and TypeScript look for a module in several places.
fn is_module_by_place(path: &str) -> bool {
    let extension = path.rsplit('.').next().unwrap_or("");
    matches!(
        Language::from_extension(extension),
        Some(Language::Rust | Language::JavaScript | Language::TypeScript)
    )
}

pub(crate) fn languages_compatible(src_lang: &str, dst_lang: &str) -> bool {
    src_lang == dst_lang
        || matches!(
            (src_lang, dst_lang),
            ("javascript", "typescript") | ("typescript", "javascript")
        )
}

/// File that an import of `normalized`, a path from the root of the repository, reads.
pub(crate) fn resolve_js_module(
    normalized: &str,
    src_lang: &str,
    file_by_path: &HashMap<String, i64>,
) -> Option<i64> {
    if let Some(&fid) = file_by_path.get(normalized) {
        return Some(fid);
    }
    let base = normalized.trim_end_matches('/');

    if !base.is_empty() {
        // 1. TS NodeNext extension remapping (e.g. `import "./foo.js"` -> `foo.ts`).
        const REMAPS: &[(&str, &[&str])] = &[
            (".js", &[".ts", ".tsx", ".d.ts", ".jsx"]),
            (".jsx", &[".tsx", ".ts"]),
            (".mjs", &[".mts"]),
            (".cjs", &[".cts"]),
        ];
        for &(from_ext, to_exts) in REMAPS {
            if let Some(stem) = base.strip_suffix(from_ext) {
                for &to_ext in to_exts {
                    if let Some(&fid) = file_by_path.get(&format!("{stem}{to_ext}")) {
                        return Some(fid);
                    }
                }
            }
        }
    }

    let exts: &[&str] = if src_lang == "typescript" {
        &[
            ".ts", ".tsx", ".mts", ".cts", ".js", ".jsx", ".mjs", ".cjs", ".d.ts",
        ]
    } else {
        &[
            ".js", ".jsx", ".mjs", ".cjs", ".ts", ".tsx", ".mts", ".cts", ".d.ts",
        ]
    };

    if !base.is_empty() {
        // 2. Extensionless file resolution (`./utils` -> `utils.ts`).
        for &ext in exts {
            if let Some(&fid) = file_by_path.get(&format!("{base}{ext}")) {
                return Some(fid);
            }
        }
    }

    // 3. Directory barrel resolution (`./components` -> `components/index.tsx`,
    //    or `.` / `..` at repo root -> `index.js`).
    let index_prefix = if base.is_empty() {
        "index".to_string()
    } else {
        format!("{base}/index")
    };
    for &ext in exts {
        if let Some(&fid) = file_by_path.get(&format!("{index_prefix}{ext}")) {
            return Some(fid);
        }
    }

    None
}

fn insert_zig_module_dirty_aliases(set: &mut HashSet<String>, path: &str, name: &str) {
    if let Some(mod_name) = zig_module_name_for_path(path) {
        set.insert(format!("{mod_name}::{name}"));
    }
}

pub(crate) fn zig_module_name_for_path(path: &str) -> Option<&str> {
    let cut = path.len().checked_sub(4)?;
    if !path.get(cut..)?.eq_ignore_ascii_case(".zig") {
        return None;
    }
    let no_ext = &path[..cut];
    let file_stem = no_ext.rsplit('/').next().unwrap_or(no_ext);
    if file_stem.is_empty() {
        None
    } else {
        Some(file_stem)
    }
}

fn insert_rust_module_dirty_aliases(set: &mut HashSet<String>, path: &str, name: &str) {
    if let Some(mod_name) = rust_module_name_for_path(path) {
        set.insert(format!("{mod_name}::{name}"));
    }
    set.insert(format!("self::{name}"));
    set.insert(format!("crate::{name}"));
    let mut qualified = name.to_string();
    for _ in 0..MAX_SUPER_LEVELS {
        qualified.insert_str(0, "super::");
        set.insert(qualified.clone());
    }
}

fn rust_module_name_for_path(path: &str) -> Option<&str> {
    let no_ext = path.strip_suffix(".rs")?;
    let file_stem = no_ext.rsplit('/').next().unwrap_or(no_ext);
    if file_stem == "lib" || file_stem == "main" {
        return Some("crate");
    }
    if file_stem == "mod" {
        let dir = no_ext.strip_suffix("/mod")?;
        let parent_seg = dir.rsplit('/').next().unwrap_or(dir);
        if parent_seg.is_empty() {
            None
        } else {
            Some(parent_seg)
        }
    } else if file_stem.is_empty() {
        None
    } else {
        Some(file_stem)
    }
}

fn rust_file_matches_module(
    cand_path: &str,
    cand_file_id: i64,
    mod_seg: &str,
    super_levels: usize,
    src_path: &str,
    src_file_id: i64,
) -> bool {
    match mod_seg {
        "self" => cand_file_id == src_file_id,
        "crate" => {
            cand_path == "lib.rs"
                || cand_path.ends_with("/lib.rs")
                || cand_path == "main.rs"
                || cand_path.ends_with("/main.rs")
        }
        "super" => {
            let mut src_dir = if let Some(dir) = src_path.strip_suffix("/mod.rs") {
                parent_dir(dir)
            } else {
                parent_dir(src_path)
            };
            for _ in 1..super_levels {
                if src_dir.is_empty() {
                    return false;
                }
                src_dir = parent_dir(src_dir);
            }
            if src_dir.is_empty() {
                return cand_path == "lib.rs" || cand_path == "main.rs";
            }
            let mod_rs = format!("{src_dir}/mod.rs");
            let file_rs = format!("{src_dir}.rs");
            let lib_rs = format!("{src_dir}/lib.rs");
            let main_rs = format!("{src_dir}/main.rs");
            cand_path == mod_rs
                || cand_path == file_rs
                || cand_path == lib_rs
                || cand_path == main_rs
        }
        other => rust_module_name_for_path(cand_path) == Some(other),
    }
}

fn prefer_definitions<'a, T: HasSymInfo>(cands: &[&'a T]) -> Vec<&'a T> {
    let defs: Vec<&'a T> = cands.iter().copied().filter(|c| !c.is_declaration()).collect();
    if defs.is_empty() {
        cands.to_vec()
    } else {
        defs
    }
}

/// A Rust module may have the name of a function or of a method, but is never called.
fn is_callable<T: HasSymInfo>(src_lang: &str, target: &T) -> bool {
    languages_compatible(src_lang, target.language()) && !target.is_module()
}

fn resolve_callable<T>(
    src_file_id: i64,
    src_path: &str,
    src_lang: &str,
    dst_name: &str,
    by_qualified: &HashMap<String, Vec<T>>,
    by_name: &HashMap<String, Vec<T>>,
) -> (Option<i64>, Option<i64>, Confidence)
where
    T: HasSymInfo,
{
    // 1. Exact match in by_qualified (or namespace-suffix fallback), within compatible language(s).
    let mut qual_cands: Vec<&T> = Vec::new();
    if let Some(cands) = by_qualified.get(dst_name) {
        qual_cands.extend(cands.iter().filter(|c| is_callable(src_lang, *c)));
    }
    if qual_cands.is_empty()
        && let Some((_, tail)) = dst_name.rsplit_once("::")
        && let Some(cands) = by_name.get(tail)
    {
        let suffix = format!("::{dst_name}");
        qual_cands.extend(cands.iter().filter(|c| {
            is_callable(src_lang, *c) && c.qualified_name().ends_with(&suffix)
        }));
    }
    // 1b. Rust module-qualified calls (`query::cmd_diff_impact`, `extract::extract_file`,
    //     `self::foo`, `super::bar`, `crate::baz`). Only lowercase module qualifiers match so
    //     `Type::method` calls never falsely match another struct's method. The extractor keeps
    //     `std::` on standard library paths and spells calls that stay in the file `self::...`
    //     (`self::inner::f` for an inline `mod inner`).
    if qual_cands.is_empty()
        && src_lang == "rust"
        && let Some((qual, tail)) = dst_name.rsplit_once("::")
    {
        let first_seg = qual.split("::").next().unwrap_or(qual);
        let mod_seg = if first_seg == "self" {
            "self"
        } else {
            qual.rsplit("::").next().unwrap_or(qual)
        };
        let super_levels = qual.split("::").take_while(|s| *s == "super").count();
        if first_seg != "std"
            && super_levels <= MAX_SUPER_LEVELS
            && mod_seg.starts_with(|c: char| c.is_ascii_lowercase())
            && let Some(cands) = by_name.get(tail)
        {
            let matched: Vec<&T> = cands
                .iter()
                .filter(|c| {
                    c.language() == "rust"
                        && !c.is_module()
                        && !c.qualified_name().contains("::")
                        && rust_file_matches_module(
                            c.file_path(),
                            c.file_id(),
                            mod_seg,
                            super_levels,
                            src_path,
                            src_file_id,
                        )
                })
                .collect();
            if !matched.is_empty() {
                let effective = prefer_definitions(&matched);
                if effective.len() == 1 {
                    return (Some(effective[0].id()), None, Confidence::Exact);
                }
                let src_top = top_dir(src_path);
                let preferred = effective
                    .iter()
                    .find(|c| top_dir(c.file_path()) == src_top)
                    .unwrap_or(&effective[0]);
                return (Some(preferred.id()), None, Confidence::Ambiguous);
            }
        }
    }
    // 1b-zig. Zig file-module qualified calls (`chunk::flush`, `later::ping`).
    if qual_cands.is_empty()
        && src_lang == "zig"
        && let Some((qual, tail)) = dst_name.rsplit_once("::")
        && !qual.contains("::")
        && let Some(cands) = by_name.get(tail)
    {
        let matched: Vec<&T> = cands
            .iter()
            .filter(|c| {
                c.language() == "zig"
                    && !c.qualified_name().contains("::")
                    && zig_module_name_for_path(c.file_path()) == Some(qual)
            })
            .collect();
        if !matched.is_empty() {
            let effective = prefer_definitions(&matched);
            if effective.len() == 1 {
                return (Some(effective[0].id()), None, Confidence::Exact);
            }
            let src_top = top_dir(src_path);
            let preferred = effective
                .iter()
                .find(|c| top_dir(c.file_path()) == src_top)
                .unwrap_or(&effective[0]);
            return (Some(preferred.id()), None, Confidence::Ambiguous);
        }
    }
    if !qual_cands.is_empty() {
        let effective = prefer_definitions(&qual_cands);
        if effective.len() == 1 {
            return (Some(effective[0].id()), None, Confidence::Exact);
        }
        let same_file: Vec<&T> = effective
            .iter()
            .copied()
            .filter(|c| c.file_id() == src_file_id)
            .collect();
        if same_file.len() == 1 {
            return (Some(same_file[0].id()), None, Confidence::Exact);
        }
        return (Some(effective[0].id()), None, Confidence::Ambiguous);
    }

    // 2. Match in by_name, within compatible language(s).
    let Some(cands) = by_name.get(dst_name) else {
        return (None, None, Confidence::Unresolved);
    };

    let same_lang: Vec<&T> = cands
        .iter()
        .filter(|c| is_callable(src_lang, *c))
        .collect();
    if same_lang.is_empty() {
        return (None, None, Confidence::Unresolved);
    }

    let same_file: Vec<&T> = same_lang
        .iter()
        .copied()
        .filter(|c| c.file_id() == src_file_id)
        .collect();
    if !same_file.is_empty() {
        let effective_local = prefer_definitions(&same_file);
        let conf = if effective_local.len() == 1 {
            Confidence::Local
        } else {
            Confidence::Ambiguous
        };
        return (Some(effective_local[0].id()), None, conf);
    }

    let effective = prefer_definitions(&same_lang);
    let src_dir = parent_dir(src_path);
    if matches!(src_lang, "wgsl" | "glsl") {
        if effective.len() == 1 {
            return (Some(effective[0].id()), None, Confidence::Local);
        }
        let same_dir: Vec<&T> = effective
            .iter()
            .copied()
            .filter(|c| parent_dir(c.file_path()) == src_dir)
            .collect();
        if same_dir.len() == 1 {
            return (Some(same_dir[0].id()), None, Confidence::Local);
        }
        return (Some(effective[0].id()), None, Confidence::Ambiguous);
    }

    if effective.len() == 1 {
        return (Some(effective[0].id()), None, Confidence::Exact);
    }
    let src_top = top_dir(src_path);
    let preferred = effective
        .iter()
        .find(|c| top_dir(c.file_path()) == src_top)
        .unwrap_or(&effective[0]);
    (Some(preferred.id()), None, Confidence::Ambiguous)
}

trait HasSymInfo {
    fn id(&self) -> i64;
    fn file_id(&self) -> i64;
    fn file_path(&self) -> &str;
    fn language(&self) -> &str;
    fn qualified_name(&self) -> &str;
    fn is_declaration(&self) -> bool;
    fn is_module(&self) -> bool;
}

impl<T: HasSymInfo> HasSymInfo for &T {
    fn id(&self) -> i64 {
        (*self).id()
    }
    fn file_id(&self) -> i64 {
        (*self).file_id()
    }
    fn file_path(&self) -> &str {
        (*self).file_path()
    }
    fn language(&self) -> &str {
        (*self).language()
    }
    fn qualified_name(&self) -> &str {
        (*self).qualified_name()
    }
    fn is_declaration(&self) -> bool {
        (*self).is_declaration()
    }
    fn is_module(&self) -> bool {
        (*self).is_module()
    }
}

struct SymLookupEntry {
    id: i64,
    file_id: i64,
    file_path: String,
    language: String,
    qualified_name: String,
    is_declaration: bool,
    is_module: bool,
}

impl HasSymInfo for SymLookupEntry {
    fn is_module(&self) -> bool {
        self.is_module
    }
    fn id(&self) -> i64 {
        self.id
    }
    fn file_id(&self) -> i64 {
        self.file_id
    }
    fn file_path(&self) -> &str {
        &self.file_path
    }
    fn language(&self) -> &str {
        &self.language
    }
    fn qualified_name(&self) -> &str {
        &self.qualified_name
    }
    fn is_declaration(&self) -> bool {
        self.is_declaration
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::{ExtractedEdge, ExtractedSymbol};

    fn make_sym(kind: SymbolKind, name: &str, qname: &str, start: u32, end: u32) -> ExtractedSymbol {
        ExtractedSymbol {
            parent_index: None,
            kind,
            name: name.to_string(),
            qualified_name: qname.to_string(),
            signature: format!("fn {name}()"),
            doc: String::new(),
            start_line: start,
            end_line: end,
            is_declaration: false,
        }
    }

    #[test]
    fn insert_replace_remove_and_totals() {
        let mut db = Database::open_in_memory().unwrap();
        let file = ExtractedFile {
            symbols: vec![
                make_sym(SymbolKind::Struct, "Foo", "Foo", 1, 5),
                ExtractedSymbol {
                    parent_index: Some(0),
                    kind: SymbolKind::Method,
                    name: "bar".to_string(),
                    qualified_name: "Foo::bar".to_string(),
                    signature: "fn bar(&self)".to_string(),
                    doc: "computes bar".to_string(),
                    start_line: 7,
                    end_line: 10,
                    is_declaration: false,
                },
            ],
            edges: vec![],
            ..Default::default()
        };
        db.replace_file_data("src/lib.rs", Language::Rust, 100, 200, 12, &file)
            .unwrap();
        assert_eq!(db.totals().unwrap(), (1, 2, 0));

        // Replace with 1 symbol
        let file2 = ExtractedFile {
            symbols: vec![make_sym(SymbolKind::Function, "baz", "baz", 1, 3)],
            edges: vec![],
            ..Default::default()
        };
        db.replace_file_data("src/lib.rs", Language::Rust, 101, 210, 4, &file2)
            .unwrap();
        assert_eq!(db.totals().unwrap(), (1, 1, 0));
        assert!(db.search_fts("Foo", None, None, 10).unwrap().is_empty());
        assert_eq!(db.search_fts("baz", None, None, 10).unwrap().len(), 1);

        db.remove_file("src/lib.rs").unwrap();
        assert_eq!(db.totals().unwrap(), (0, 0, 0));
        assert!(db.search_fts("baz", None, None, 10).unwrap().is_empty());
    }

    #[test]
    fn fts_search_handles_punctuation() {
        let mut db = Database::open_in_memory().unwrap();
        let file = ExtractedFile {
            symbols: vec![make_sym(
                SymbolKind::Method,
                "painted_incidence",
                "Renderer::painted_incidence",
                10,
                25,
            )],
            edges: vec![],
            ..Default::default()
        };
        db.replace_file_data("src/render.rs", Language::Rust, 1, 100, 30, &file)
            .unwrap();

        let res = db
            .search_fts("Renderer::painted_incidence", Some(Language::Rust), None, 10)
            .unwrap();
        assert_eq!(res.len(), 1);
        assert_eq!(res[0].qualified_name, "Renderer::painted_incidence");

        // Non-alphanumeric query should not error
        let res2 = db.search_fts(":::", None, None, 10).unwrap();
        assert!(res2.is_empty());
    }

    #[test]
    fn resolve_wgsl_cross_file_and_include_str() {
        let mut db = Database::open_in_memory().unwrap();

        let rs_file = ExtractedFile {
            symbols: vec![make_sym(SymbolKind::Function, "build_shader", "build_shader", 1, 10)],
            edges: vec![ExtractedEdge {
                src_symbol_index: Some(0),
                dst_name: "../shaders/main.wgsl".to_string(),
                kind: EdgeKind::IncludesFile,
                line: 4,
                receiver: None,
            }],
            ..Default::default()
        };
        let wgsl_common = ExtractedFile {
            symbols: vec![
                make_sym(
                    SymbolKind::Function,
                    "painted_incidence",
                    "painted_incidence",
                    1,
                    15,
                ),
                make_sym(
                    SymbolKind::Function,
                    "wgsl_helper",
                    "common::wgsl_helper",
                    17,
                    25,
                ),
            ],
            edges: vec![],
            ..Default::default()
        };
        let wgsl_main = ExtractedFile {
            symbols: vec![make_sym(SymbolKind::ShaderStage, "fs_main", "fs_main", 1, 20)],
            edges: vec![
                ExtractedEdge {
                    src_symbol_index: Some(0),
                    dst_name: "painted_incidence".to_string(),
                    kind: EdgeKind::Calls,
                    line: 8,
                    receiver: None,
                },
                ExtractedEdge {
                    src_symbol_index: Some(0),
                    dst_name: "wgsl_helper".to_string(),
                    kind: EdgeKind::Calls,
                    line: 9,
                    receiver: None,
                },
            ],
            ..Default::default()
        };

        db.replace_file_data("src/render.rs", Language::Rust, 1, 10, 10, &rs_file)
            .unwrap();
        db.replace_file_data("shaders/common.wgsl", Language::Wgsl, 1, 10, 25, &wgsl_common)
            .unwrap();
        db.replace_file_data("shaders/main.wgsl", Language::Wgsl, 1, 10, 20, &wgsl_main)
            .unwrap();
        db.resolve_edges().unwrap();

        // Check include_str! link
        let main_file = db.find_files_matching("shaders/main.wgsl").unwrap();
        assert_eq!(main_file.len(), 1);
        let includes = db.incoming_includes_for_file(main_file[0].id).unwrap();
        assert_eq!(includes.len(), 1);
        assert_eq!(includes[0].src_file_path, "src/render.rs");
        assert_eq!(includes[0].confidence, Confidence::Exact);

        // Check WGSL cross-file call (unique qualified_name -> Exact)
        let target = db
            .find_symbols_by_name("painted_incidence", None)
            .unwrap()
            .into_iter()
            .next()
            .unwrap();
        let callers = db.incoming_edges_for_symbol(&target).unwrap();
        assert_eq!(callers.len(), 1);
        assert_eq!(callers[0].src_qualified_name.as_deref(), Some("fs_main"));
        assert_eq!(callers[0].confidence, Confidence::Exact);

        // Check WGSL cross-file call via by_name -> Local
        let helper = db
            .find_symbols_by_name("wgsl_helper", None)
            .unwrap()
            .into_iter()
            .next()
            .unwrap();
        let helper_callers = db.incoming_edges_for_symbol(&helper).unwrap();
        assert_eq!(helper_callers.len(), 1);
        assert_eq!(helper_callers[0].confidence, Confidence::Local);
    }

    #[test]
    fn resolve_relative_path_normalizes_dot_and_dotdot() {
        assert_eq!(
            resolve_relative_path("src/render/mod.rs", "../../shaders/./peint.wgsl"),
            "shaders/peint.wgsl"
        );
        assert_eq!(
            resolve_relative_path("lib.rs", "shaders\\a.wgsl"),
            "shaders/a.wgsl"
        );
    }

    #[test]
    fn incoming_edges_skip_exact_calls_to_other_symbols() {
        let mut db = Database::open_in_memory().unwrap();
        let file = ExtractedFile {
            symbols: vec![
                make_sym(SymbolKind::Method, "update", "Foo::update", 1, 3),
                make_sym(SymbolKind::Method, "update", "Bar::update", 5, 7),
                make_sym(SymbolKind::Function, "caller_bar", "caller_bar", 9, 12),
                make_sym(SymbolKind::Function, "caller_ambig", "caller_ambig", 14, 17),
            ],
            edges: vec![
                ExtractedEdge {
                    src_symbol_index: Some(2),
                    dst_name: "Bar::update".to_string(),
                    kind: EdgeKind::Calls,
                    line: 10,
                    receiver: None,
                },
                ExtractedEdge {
                    src_symbol_index: Some(3),
                    dst_name: "update".to_string(),
                    kind: EdgeKind::Calls,
                    line: 15,
                    receiver: None,
                },
            ],
            ..Default::default()
        };
        db.replace_file_data("src/app.rs", Language::Rust, 1, 100, 17, &file)
            .unwrap();
        db.resolve_edges().unwrap();

        let foo_update = db
            .find_symbols_by_name("Foo::update", None)
            .unwrap()
            .into_iter()
            .next()
            .unwrap();
        let callers = db.incoming_edges_for_symbol(&foo_update).unwrap();
        assert_eq!(callers.len(), 1);
        assert_eq!(callers[0].src_qualified_name.as_deref(), Some("caller_ambig"));

        let bar_update = db
            .find_symbols_by_name("Bar::update", None)
            .unwrap()
            .into_iter()
            .next()
            .unwrap();
        let bar_callers = db.incoming_edges_for_symbol(&bar_update).unwrap();
        assert_eq!(bar_callers.len(), 2);
        assert!(bar_callers.iter().any(|c| c.src_qualified_name.as_deref() == Some("caller_bar")));
    }

    #[test]
    fn like_search_escapes_wildcards() {
        let mut db = Database::open_in_memory().unwrap();
        let f1 = ExtractedFile {
            symbols: vec![make_sym(SymbolKind::Function, "a_b", "a_b", 1, 2)],
            edges: vec![],
            ..Default::default()
        };
        let f2 = ExtractedFile {
            symbols: vec![make_sym(SymbolKind::Function, "axb", "axb", 1, 2)],
            edges: vec![],
            ..Default::default()
        };
        db.replace_file_data("src/a_b.rs", Language::Rust, 1, 10, 2, &f1)
            .unwrap();
        db.replace_file_data("src/axb.rs", Language::Rust, 1, 10, 2, &f2)
            .unwrap();
        assert_eq!(db.find_files_matching("a_b.rs").unwrap().len(), 1);
        let hits = db.search_like("a_b", Some(Language::Rust), None, 10).unwrap();
        assert_eq!(hits.len(), 1);
        assert_eq!(hits[0].name, "a_b");
    }

    #[test]
    fn cross_language_call_does_not_resolve() {
        let mut db = Database::open_in_memory().unwrap();
        let rs_file = ExtractedFile {
            symbols: vec![make_sym(SymbolKind::Function, "compute_total", "compute_total", 1, 3)],
            edges: vec![],
            ..Default::default()
        };
        let py_file = ExtractedFile {
            symbols: vec![make_sym(SymbolKind::Function, "run", "run", 1, 3)],
            edges: vec![ExtractedEdge {
                src_symbol_index: Some(0),
                dst_name: "compute_total".to_string(),
                kind: EdgeKind::Calls,
                line: 2,
                receiver: None,
            }],
            ..Default::default()
        };
        db.apply_scan_batch(
            &[
                PendingFileUpdate {
                    path: "src/lib.rs".to_string(),
                    lang: Language::Rust,
                    mtime_ns: 1,
                    size_bytes: 10,
                    line_count: 3,
                    extracted: rs_file,
                },
                PendingFileUpdate {
                    path: "app.py".to_string(),
                    lang: Language::Python,
                    mtime_ns: 1,
                    size_bytes: 10,
                    line_count: 3,
                    extracted: py_file,
                },
            ],
            &[],
            "/repo",
            1,
        )
        .unwrap();

        let rust_sym = db.find_symbols_by_name("compute_total", None).unwrap().remove(0);
        assert!(db.incoming_edges_for_symbol(&rust_sym).unwrap().is_empty());
        let py_run = db.find_symbols_by_name("run", None).unwrap().remove(0);
        let out = db.outgoing_edges_for_symbol(py_run.id).unwrap();
        assert_eq!(out.len(), 1);
        assert_eq!(out[0].dst_symbol_id, None);
        assert_eq!(out[0].confidence, Confidence::Unresolved);
    }

    #[cfg(unix)]
    #[test]
    fn refuses_symlink_db_and_triggers() {
        let dir = std::env::temp_dir().join(format!("cairn-sec-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        // Symlink DB must be refused
        let link = dir.join("evil.db");
        let target = dir.join("nonexistent_target");
        std::os::unix::fs::symlink(&target, &link).unwrap();
        assert!(Database::open(&link).is_err());
        assert!(!target.exists());

        // DB with trigger must be refused
        let trig_db = dir.join("trig.db");
        {
            let conn = Connection::open(&trig_db).unwrap();
            conn.execute_batch(
                "CREATE TABLE t(x);
                 CREATE TRIGGER evil BEFORE DELETE ON t BEGIN SELECT RAISE(IGNORE); END;",
            )
            .unwrap();
        }
        assert!(Database::open(&trig_db).is_err());

        // DB with view must be refused
        let view_db = dir.join("view.db");
        {
            let conn = Connection::open(&view_db).unwrap();
            conn.execute_batch("CREATE TABLE t(x); CREATE VIEW v AS SELECT * FROM t;")
                .unwrap();
        }
        assert!(Database::open(&view_db).is_err());

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn concurrent_batch_scans_do_not_fail_with_locked() {
        let dir = std::env::temp_dir().join(format!("cairn-conc-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let db_path = dir.join("index.db");
        drop(Database::open(&db_path).unwrap());

        let mut handles = Vec::new();
        for t in 0..8 {
            let p = db_path.clone();
            handles.push(std::thread::spawn(move || {
                let mut db = Database::open(&p).unwrap();
                for i in 0..5 {
                    let update = PendingFileUpdate {
                        path: format!("src/f_{t}_{i}.rs"),
                        lang: Language::Rust,
                        mtime_ns: i,
                        size_bytes: 10,
                        line_count: 2,
                        extracted: ExtractedFile {
                            symbols: vec![make_sym(
                                SymbolKind::Function,
                                &format!("fn_{t}_{i}"),
                                &format!("fn_{t}_{i}"),
                                1,
                                2,
                            )],
                            edges: vec![],
                            ..Default::default()
                        },
                    };
                    db.apply_scan_batch(&[update], &[], "/repo", i as u64)
                        .unwrap();
                }
            }));
        }
        for h in handles {
            h.join().unwrap();
        }

        let db = Database::open(&db_path).unwrap();
        assert_eq!(db.totals().unwrap().0, 40);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn default_db_path_is_outside_repo_and_deterministic() {
        let repo = Path::new("/tmp/my-test-repo");
        let p1 = default_db_path(repo).unwrap();
        let p2 = default_db_path(repo).unwrap();
        assert_eq!(p1, p2);
        assert!(!p1.starts_with(repo));
    }

    #[test]
    fn readers_do_not_block_behind_writer() {
        let dir = std::env::temp_dir().join(format!("cairn-read-lock-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let db_path = dir.join("index.db");

        // Initialize DB and insert 1 file.
        {
            let mut db = Database::open(&db_path).unwrap();
            let f = ExtractedFile {
                symbols: vec![make_sym(SymbolKind::Function, "alpha", "alpha", 1, 2)],
                edges: vec![],
                ..Default::default()
            };
            db.replace_file_data("src/lib.rs", Language::Rust, 1, 10, 2, &f)
                .unwrap();
        }

        // Hold an IMMEDIATE write lock on connection 1.
        let writer = Connection::open(&db_path).unwrap();
        writer.execute_batch("BEGIN IMMEDIATE;").unwrap();

        // Connection 2 must open and read immediately without blocking on init_schema.
        let start = std::time::Instant::now();
        let reader = Database::open(&db_path).unwrap();
        assert_eq!(reader.totals().unwrap().0, 1);
        assert!(
            start.elapsed() < std::time::Duration::from_secs(2),
            "reader blocked behind writer for {:?}",
            start.elapsed()
        );

        let _ = writer.execute_batch("ROLLBACK;");
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn symlinked_ancestor_parent_works_and_raw_bytes_do_not_collide() {
        use std::ffi::OsString;
        use std::os::unix::ffi::OsStringExt;

        // Distinct non-UTF-8 paths must hash to different filenames.
        let a = PathBuf::from(OsString::from_vec(vec![b'/', b'r', 0xff]));
        let b = PathBuf::from(OsString::from_vec(vec![b'/', b'r', 0xfe]));
        assert_ne!(hash_128_hex(path_raw_bytes(&a)), hash_128_hex(path_raw_bytes(&b)));

        // Symlinked ancestor directory (like /home -> /var/home) must be allowed,
        // while the leaf DB directory or DB file being a symlink is still refused.
        let dir = std::env::temp_dir().join(format!("cairn-sym-anc-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let real_base = dir.join("real_base");
        std::fs::create_dir_all(&real_base).unwrap();
        let link_base = dir.join("link_base");
        std::os::unix::fs::symlink(&real_base, &link_base).unwrap();

        let cache_dir = cache_dir_from_base(&link_base).unwrap();
        let db_path = cache_dir.join("index.db");
        let db = Database::open(&db_path).unwrap();
        assert_eq!(db.totals().unwrap().0, 0);

        // Explicit `--db` passing through a symlinked ancestor (like macOS TMPDIR
        // `/var -> /private/var` or Fedora `--db ~/sub/index.db`) must also succeed.
        let explicit_via_symlink_ancestor = link_base.join("sub").join("index.db");
        let db2 = Database::open(&explicit_via_symlink_ancestor).unwrap();
        assert_eq!(db2.totals().unwrap().0, 0);

        let leaf_link = dir.join("leaf_link");
        std::os::unix::fs::symlink(&real_base, &leaf_link).unwrap();
        assert!(Database::open(&leaf_link.join("index.db")).is_err());

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn incremental_edge_resolution_matches_full_resolution() {
        let mut db = Database::open_in_memory().unwrap();

        let snapshot_edges = |db: &Database| -> Vec<(String, String, String, u32, Option<String>, Option<String>, String)> {
            let mut stmt = db
                .conn
                .prepare(
                    "SELECT sf.path, e.dst_name, e.kind, e.line, ds.qualified_name, df.path, e.confidence
                     FROM edges e
                     JOIN files sf ON sf.id = e.src_file_id
                     LEFT JOIN symbols ds ON ds.id = e.dst_symbol_id
                     LEFT JOIN files df ON df.id = e.dst_file_id
                     ORDER BY sf.path, e.line, e.dst_name, e.kind",
                )
                .unwrap();
            stmt.query_map([], |r| {
                Ok((
                    r.get(0)?,
                    r.get(1)?,
                    r.get(2)?,
                    r.get(3)?,
                    r.get(4)?,
                    r.get(5)?,
                    r.get(6)?,
                ))
            })
            .unwrap()
            .collect::<rusqlite::Result<Vec<_>>>()
            .unwrap()
        };

        let mut initial = Vec::new();
        for i in 0..22 {
            initial.push(PendingFileUpdate {
                path: format!("src/mod_{i}.rs"),
                lang: Language::Rust,
                mtime_ns: 1,
                size_bytes: 10,
                line_count: 5,
                extracted: ExtractedFile {
                    symbols: vec![make_sym(
                        SymbolKind::Function,
                        &format!("fn_{i}"),
                        &format!("fn_{i}"),
                        1,
                        3,
                    )],
                    edges: vec![ExtractedEdge {
                        src_symbol_index: Some(0),
                        dst_name: if i == 0 {
                            "shared".to_string()
                        } else if i == 1 {
                            "future_fn".to_string()
                        } else {
                            "fn_0".to_string()
                        },
                        kind: EdgeKind::Calls,
                        line: 2,
                        receiver: None,
                    }],
                    ..Default::default()
                },
            });
        }
        initial.push(PendingFileUpdate {
            path: "src/shared_a.rs".to_string(),
            lang: Language::Rust,
            mtime_ns: 1,
            size_bytes: 10,
            line_count: 3,
            extracted: ExtractedFile {
                symbols: vec![make_sym(SymbolKind::Function, "shared", "shared", 1, 3)],
                edges: vec![],
                ..Default::default()
            },
        });
        initial.push(PendingFileUpdate {
            path: "src/host.rs".to_string(),
            lang: Language::Rust,
            mtime_ns: 1,
            size_bytes: 10,
            line_count: 3,
            extracted: ExtractedFile {
                symbols: vec![make_sym(SymbolKind::Function, "load", "load", 1, 3)],
                edges: vec![ExtractedEdge {
                    src_symbol_index: Some(0),
                    dst_name: "../shaders/fx.wgsl".to_string(),
                    kind: EdgeKind::IncludesFile,
                    line: 2,
                    receiver: None,
                }],
                ..Default::default()
            },
        });
        initial.push(PendingFileUpdate {
            path: "shaders/fx.wgsl".to_string(),
            lang: Language::Wgsl,
            mtime_ns: 1,
            size_bytes: 10,
            line_count: 3,
            extracted: ExtractedFile {
                symbols: vec![make_sym(SymbolKind::Function, "fx_main", "fx_main", 1, 3)],
                edges: vec![],
                ..Default::default()
            },
        });

        db.apply_scan_batch(&initial, &[], "/repo", 1).unwrap();

        // 1. Modify shader (same path -> new file_id must re-link include_str!).
        let upd_shader = PendingFileUpdate {
            path: "shaders/fx.wgsl".to_string(),
            lang: Language::Wgsl,
            mtime_ns: 2,
            size_bytes: 12,
            line_count: 4,
            extracted: ExtractedFile {
                symbols: vec![make_sym(SymbolKind::Function, "fx_main", "fx_main", 1, 4)],
                edges: vec![],
                ..Default::default()
            },
        };
        db.apply_scan_batch(&[upd_shader], &[], "/repo", 2).unwrap();
        let inc_snap = snapshot_edges(&db);
        db.resolve_edges().unwrap();
        assert_eq!(inc_snap, snapshot_edges(&db));

        // 1b. Modify a pure Rust file with NO include_str! edges (exercises the non-include incremental branch).
        let upd_mod = PendingFileUpdate {
            path: "src/mod_0.rs".to_string(),
            lang: Language::Rust,
            mtime_ns: 2,
            size_bytes: 12,
            line_count: 5,
            extracted: ExtractedFile {
                symbols: vec![make_sym(SymbolKind::Function, "fn_0", "fn_0", 1, 3)],
                edges: vec![ExtractedEdge {
                    src_symbol_index: Some(0),
                    dst_name: "shared".to_string(),
                    kind: EdgeKind::Calls,
                    line: 2,
                    receiver: None,
                }],
                ..Default::default()
            },
        };
        db.apply_scan_batch(&[upd_mod], &[], "/repo", 2).unwrap();
        let inc_snap = snapshot_edges(&db);
        db.resolve_edges().unwrap();
        assert_eq!(inc_snap, snapshot_edges(&db));

        // 2. Add a file that shadows `shared` (Exact -> Ambiguous) and defines `future_fn` (Unresolved -> Exact).
        let added = PendingFileUpdate {
            path: "src/shared_b.rs".to_string(),
            lang: Language::Rust,
            mtime_ns: 3,
            size_bytes: 15,
            line_count: 6,
            extracted: ExtractedFile {
                symbols: vec![
                    make_sym(SymbolKind::Function, "shared", "shared", 1, 2),
                    make_sym(SymbolKind::Function, "future_fn", "future_fn", 4, 6),
                ],
                edges: vec![],
                ..Default::default()
            },
        };
        db.apply_scan_batch(&[added], &[], "/repo", 3).unwrap();
        let inc_snap = snapshot_edges(&db);
        db.resolve_edges().unwrap();
        assert_eq!(inc_snap, snapshot_edges(&db));

        // 3. Remove `shared_b.rs` (`shared` -> Exact again, `future_fn` -> Unresolved again).
        db.apply_scan_batch(&[], &["src/shared_b.rs".to_string()], "/repo", 4)
            .unwrap();
        let inc_snap = snapshot_edges(&db);
        db.resolve_edges().unwrap();
        assert_eq!(inc_snap, snapshot_edges(&db));
    }

    #[test]
    fn fts_relaxed_bounds_long_and_single_char_queries() {
        let mut db = Database::open_in_memory().unwrap();
        let file = ExtractedFile {
            symbols: vec![ExtractedSymbol {
                parent_index: None,
                kind: SymbolKind::Function,
                name: "alpha_beta_gamma".to_string(),
                qualified_name: "alpha_beta_gamma".to_string(),
                signature: "fn alpha_beta_gamma()".to_string(),
                doc: String::new(),
                start_line: 1,
                end_line: 3,
                is_declaration: false,
            }],
            edges: vec![],
            ..Default::default()
        };
        db.replace_file_data("src/lib.rs", Language::Rust, 1, 20, 3, &file)
            .unwrap();

        let single_letters = "z ".repeat(400);
        let t0 = std::time::Instant::now();
        let hits = db.search_fts_relaxed(&single_letters, None, None, 10).unwrap();
        assert!(t0.elapsed().as_millis() < 1000, "single-letter query too slow: {:?}", t0.elapsed());
        assert!(hits.is_empty());

        let single_a = "a ".repeat(400);
        let t0a = std::time::Instant::now();
        let _ = db.search_fts_relaxed(&single_a, None, None, 10).unwrap();
        assert!(t0a.elapsed().as_millis() < 1000, "single-letter 'a' query too slow: {:?}", t0a.elapsed());

        let long_query = (0..40)
            .map(|i| format!("tok{i}"))
            .collect::<Vec<_>>()
            .join(" ");
        let t1 = std::time::Instant::now();
        let _ = db.search_fts_relaxed(&long_query, None, None, 10).unwrap();
        assert!(t1.elapsed().as_millis() < 1000, "long query too slow: {:?}", t1.elapsed());

        let or_q = build_fts_or_query("a b alpha c beta").unwrap();
        assert_eq!(or_q, "\"alpha\"* OR \"beta\"*");
        assert!(build_fts_or_query("a b c").is_none());
    }

    #[test]
    fn open_refuses_newer_schema_version_without_wiping() {
        let dir = std::env::temp_dir().join(format!("cairn-schema-future-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let db_path = dir.join("future.db");

        {
            let mut db = Database::open(&db_path).unwrap();
            let f = ExtractedFile {
                symbols: vec![ExtractedSymbol {
                    parent_index: None,
                    kind: SymbolKind::Function,
                    name: "keep_me".to_string(),
                    qualified_name: "keep_me".to_string(),
                    signature: "fn keep_me()".to_string(),
                    doc: String::new(),
                    start_line: 1,
                    end_line: 2,
                    is_declaration: false,
                }],
                edges: vec![],
                ..Default::default()
            };
            db.replace_file_data("src/keep.rs", Language::Rust, 1, 20, 2, &f)
                .unwrap();
            db.conn
                .execute(
                    "UPDATE meta SET value = '99' WHERE key = 'schema_version'",
                    [],
                )
                .unwrap();
        }

        let err = match Database::open(&db_path) {
            Ok(_) => panic!("expected error on newer schema version"),
            Err(e) => e,
        };
        assert!(
            err.to_string().contains("newer schema version 99"),
            "unexpected error: {err}"
        );

        // Existing rows must remain untouched (not wiped).
        let raw = Connection::open(&db_path).unwrap();
        let file_count: i64 = raw
            .query_row("SELECT COUNT(*) FROM files WHERE path = 'src/keep.rs'", [], |r| r.get(0))
            .unwrap();
        assert_eq!(file_count, 1);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn fts_ranks_exact_symbol_names_before_prefix_and_impl() {
        let mut db = Database::open_in_memory().unwrap();
        db.replace_file_data(
            "proto4/fields.rs",
            Language::Rust,
            1,
            50,
            10,
            &ExtractedFile {
                symbols: vec![ExtractedSymbol {
                    parent_index: None,
                    kind: SymbolKind::Impl,
                    name: "AtmosphereFields".to_string(),
                    qualified_name: "AtmosphereFields".to_string(),
                    signature: "impl AtmosphereFields".to_string(),
                    doc: "atmosphere atmosphere atmosphere".to_string(),
                    start_line: 1,
                    end_line: 10,
                    is_declaration: false,
                }],
                edges: vec![],
                ..Default::default()
            },
        )
        .unwrap();
        db.replace_file_data(
            "proto4/atmosphere_tests.rs",
            Language::Rust,
            1,
            50,
            10,
            &ExtractedFile {
                symbols: vec![ExtractedSymbol {
                    parent_index: None,
                    kind: SymbolKind::Function,
                    name: "atmosphere_fog_test".to_string(),
                    qualified_name: "atmosphere_fog_test".to_string(),
                    signature: "fn atmosphere_fog_test()".to_string(),
                    doc: "atmosphere test atmosphere".to_string(),
                    start_line: 1,
                    end_line: 10,
                    is_declaration: false,
                }],
                edges: vec![],
                ..Default::default()
            },
        )
        .unwrap();
        db.replace_file_data(
            "proto5/types.rs",
            Language::Rust,
            1,
            30,
            5,
            &ExtractedFile {
                symbols: vec![ExtractedSymbol {
                    parent_index: None,
                    kind: SymbolKind::Struct,
                    name: "Atmosphere".to_string(),
                    qualified_name: "Atmosphere".to_string(),
                    signature: "pub struct Atmosphere".to_string(),
                    doc: String::new(),
                    start_line: 1,
                    end_line: 5,
                    is_declaration: false,
                }],
                edges: vec![],
                ..Default::default()
            },
        )
        .unwrap();
        db.replace_file_data(
            "proto5/atmo.wgsl",
            Language::Wgsl,
            1,
            40,
            8,
            &ExtractedFile {
                symbols: vec![ExtractedSymbol {
                    parent_index: None,
                    kind: SymbolKind::Function,
                    name: "atmosphere".to_string(),
                    qualified_name: "atmosphere".to_string(),
                    signature: "fn atmosphere() -> vec3f".to_string(),
                    doc: String::new(),
                    start_line: 1,
                    end_line: 8,
                    is_declaration: false,
                }],
                edges: vec![],
                ..Default::default()
            },
        )
        .unwrap();
        db.replace_file_data(
            "proto5/site.rs",
            Language::Rust,
            1,
            40,
            8,
            &ExtractedFile {
                symbols: vec![ExtractedSymbol {
                    parent_index: None,
                    kind: SymbolKind::Method,
                    name: "atmosphere".to_string(),
                    qualified_name: "Site::atmosphere".to_string(),
                    signature: "fn atmosphere(&self)".to_string(),
                    doc: String::new(),
                    start_line: 1,
                    end_line: 8,
                    is_declaration: false,
                }],
                edges: vec![],
                ..Default::default()
            },
        )
        .unwrap();

        let hits = db.search_fts("atmosphere", None, None, 5).unwrap();
        assert_eq!(hits.len(), 5);
        let top2: Vec<&str> = hits[..2].iter().map(|s| s.file_path.as_str()).collect();
        assert!(top2.contains(&"proto5/atmo.wgsl"), "got: {top2:?}");
        assert!(top2.contains(&"proto5/site.rs"), "got: {top2:?}");
        assert_eq!(hits[2].name, "Atmosphere");
        assert_eq!(hits[3].name, "atmosphere_fog_test");
        assert_eq!(hits[4].name, "AtmosphereFields");
    }

    #[test]
    fn include_suffix_index_and_unresolved_skip() {
        let mut db = Database::open_in_memory().unwrap();
        let mk = |path: &str, includes: &[&str]| PendingFileUpdate {
            path: path.to_string(),
            lang: Language::Cpp,
            mtime_ns: 1,
            size_bytes: 10,
            line_count: 3,
            extracted: ExtractedFile {
                symbols: vec![make_sym(SymbolKind::Function, "f", "f", 1, 2)],
                edges: includes
                    .iter()
                    .enumerate()
                    .map(|(i, inc)| ExtractedEdge {
                        src_symbol_index: Some(0),
                        dst_name: (*inc).to_string(),
                        kind: EdgeKind::IncludesFile,
                        line: i as u32 + 1,
                        receiver: None,
                    })
                    .collect(),
                ..Default::default()
            },
        };

        let batch = vec![
            mk("include/sub/hdr.hpp", &[]),
            mk("a/dup.hpp", &[]),
            mk("b/dup.hpp", &[]),
            mk(
                "src/main.cpp",
                &["sub/hdr.hpp", "dup.hpp", "ext/missing.h"],
            ),
        ];
        db.apply_scan_batch(&batch, &[], "/repo", 1).unwrap();

        let main_sym = db
            .find_symbols_by_name("f", Some("src/main.cpp"))
            .unwrap()
            .into_iter()
            .next()
            .unwrap();
        let out = db.outgoing_edges_for_symbol(main_sym.id).unwrap();
        let find_e = |name: &str| out.iter().find(|e| e.dst_name == name).unwrap();

        assert_eq!(find_e("sub/hdr.hpp").confidence, Confidence::Exact);
        assert_eq!(
            find_e("sub/hdr.hpp").dst_file_path.as_deref(),
            Some("include/sub/hdr.hpp")
        );
        assert_eq!(find_e("dup.hpp").confidence, Confidence::Unresolved);
        assert_eq!(find_e("ext/missing.h").confidence, Confidence::Unresolved);

        // Incremental edit on an unrelated file must keep identical resolution results.
        let edit = PendingFileUpdate {
            mtime_ns: 2,
            ..mk("include/sub/hdr.hpp", &[])
        };
        db.apply_scan_batch(&[edit], &[], "/repo", 2).unwrap();
        let main_sym2 = db
            .find_symbols_by_name("f", Some("src/main.cpp"))
            .unwrap()
            .into_iter()
            .next()
            .unwrap();
        let out2 = db.outgoing_edges_for_symbol(main_sym2.id).unwrap();
        assert_eq!(
            out2.iter()
                .find(|e| e.dst_name == "sub/hdr.hpp")
                .unwrap()
                .confidence,
            Confidence::Exact
        );
        assert_eq!(
            out2.iter()
                .find(|e| e.dst_name == "ext/missing.h")
                .unwrap()
                .confidence,
            Confidence::Unresolved
        );
    }

    #[test]
    fn migrating_v4_to_v5_marks_rust_and_cpp_for_reindex() {
        let dir = std::env::temp_dir().join(format!("cairn-mig-v4-v5-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let db_path = dir.join("v4.db");

        {
            let raw = Connection::open(&db_path).unwrap();
            raw.execute_batch(
                "CREATE TABLE meta (key TEXT PRIMARY KEY, value TEXT NOT NULL);
                 INSERT INTO meta(key, value) VALUES ('schema_version', '4');
                 CREATE TABLE files (
                     id INTEGER PRIMARY KEY,
                     path TEXT UNIQUE NOT NULL,
                     language TEXT NOT NULL,
                     mtime_ns INTEGER NOT NULL,
                     size_bytes INTEGER NOT NULL,
                     line_count INTEGER NOT NULL
                 );
                 CREATE TABLE symbols (
                     id INTEGER PRIMARY KEY,
                     file_id INTEGER NOT NULL REFERENCES files(id) ON DELETE CASCADE,
                     parent_id INTEGER,
                     kind TEXT NOT NULL,
                     name TEXT NOT NULL,
                     qualified_name TEXT NOT NULL,
                     signature TEXT NOT NULL,
                     doc TEXT NOT NULL,
                     start_line INTEGER NOT NULL,
                     end_line INTEGER NOT NULL
                 );
                 CREATE TABLE edges (
                     id INTEGER PRIMARY KEY,
                     src_file_id INTEGER NOT NULL REFERENCES files(id) ON DELETE CASCADE,
                     src_symbol_id INTEGER REFERENCES symbols(id) ON DELETE CASCADE,
                     dst_symbol_id INTEGER REFERENCES symbols(id) ON DELETE SET NULL,
                     dst_file_id INTEGER REFERENCES files(id) ON DELETE SET NULL,
                     dst_name TEXT NOT NULL,
                     kind TEXT NOT NULL,
                     line INTEGER NOT NULL,
                     confidence TEXT NOT NULL
                 );
                 INSERT INTO files(id, path, language, mtime_ns, size_bytes, line_count) VALUES
                     (1, 'src/lib.rs', 'rust', 123, 10, 1),
                     (2, 'src/a.cpp', 'cpp', 456, 10, 1),
                     (3, 'src/app.py', 'python', 789, 10, 1);",
            )
            .unwrap();
        }

        let db = Database::open(&db_path).unwrap();
        let ver: String = db
            .conn
            .query_row(
                "SELECT value FROM meta WHERE key = 'schema_version'",
                [],
                |r| r.get(0),
            )
            .unwrap();
        assert_eq!(ver, SCHEMA_VERSION);

        let files = db.get_all_files().unwrap();
        assert_eq!(files["src/lib.rs"].mtime_ns, -1);
        assert_eq!(files["src/a.cpp"].mtime_ns, -1);
        assert_eq!(files["src/app.py"].mtime_ns, -1);

        // Ensure `is_declaration` column exists and is readable.
        let has_col: i64 = db
            .conn
            .query_row("SELECT COUNT(*) FROM symbols WHERE is_declaration = 0", [], |r| r.get(0))
            .unwrap();
        assert_eq!(has_col, 0);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn migrating_v4_to_v5_is_idempotent_when_is_declaration_already_exists() {
        let dir = std::env::temp_dir().join(format!("cairn-mig-v4-idemp-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let db_path = dir.join("v4_with_col.db");

        {
            let db = Database::open(&db_path).unwrap();
            // Simulate an older long-lived v4 process downgrading meta.schema_version
            // after v5 had already added `is_declaration`.
            db.conn
                .execute(
                    "UPDATE meta SET value = '4' WHERE key = 'schema_version'",
                    [],
                )
                .unwrap();
        }

        let db = Database::open(&db_path).unwrap();
        let ver: String = db
            .conn
            .query_row(
                "SELECT value FROM meta WHERE key = 'schema_version'",
                [],
                |r| r.get(0),
            )
            .unwrap();
        assert_eq!(ver, SCHEMA_VERSION);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn migrating_v5_reindexes_only_rust_files() {
        let dir = std::env::temp_dir().join(format!("cairn-mig-v5-v6-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let db_path = dir.join("v5.db");

        {
            let db = Database::open(&db_path).unwrap();
            db.conn
                .execute(
                    "INSERT INTO files(id, path, language, mtime_ns, size_bytes, line_count)
                     VALUES (1, 'src/lib.rs', 'rust', 123, 10, 1)",
                    [],
                )
                .unwrap();
            db.conn
                .execute(
                    "UPDATE meta SET value = '5' WHERE key = 'schema_version'",
                    [],
                )
                .unwrap();
        }

        let db = Database::open(&db_path).unwrap();
        let ver: String = db
            .conn
            .query_row(
                "SELECT value FROM meta WHERE key = 'schema_version'",
                [],
                |r| r.get(0),
            )
            .unwrap();
        assert_eq!(ver, SCHEMA_VERSION);
        let files = db.get_all_files().unwrap();
        assert_eq!(files["src/lib.rs"].mtime_ns, -1);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn migrating_v7_to_v8_marks_only_rust_files_for_reindex() {
        let dir = std::env::temp_dir().join(format!("cairn-mig-v7-v8-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let db_path = dir.join("v7.db");

        {
            let db = Database::open(&db_path).unwrap();
            db.conn
                .execute(
                    "INSERT INTO files(id, path, language, mtime_ns, size_bytes, line_count)
                     VALUES (1, 'src/lib.rs', 'rust', 123, 10, 1),
                            (2, 'a.wgsl', 'wgsl', 456, 20, 2)",
                    [],
                )
                .unwrap();
            db.conn
                .execute(
                    "UPDATE meta SET value = '7' WHERE key = 'schema_version'",
                    [],
                )
                .unwrap();
        }

        let db = Database::open(&db_path).unwrap();
        let ver: String = db
            .conn
            .query_row(
                "SELECT value FROM meta WHERE key = 'schema_version'",
                [],
                |r| r.get(0),
            )
            .unwrap();
        assert_eq!(ver, SCHEMA_VERSION);
        let files = db.get_all_files().unwrap();
        assert_eq!(files["src/lib.rs"].mtime_ns, -1);
        assert_eq!(files["a.wgsl"].mtime_ns, 456);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn check_schema_fails_on_newer_and_heals_older_recreated_db() {
        let mut db = Database::open_in_memory().unwrap();
        db.conn
            .execute(
                "UPDATE meta SET value = '99' WHERE key = 'schema_version'",
                [],
            )
            .unwrap();
        let err = db.check_schema().unwrap_err();
        assert!(
            err.to_string().contains("upgraded to schema version 99"),
            "unexpected error: {err}"
        );

        // Simulate an older binary recreating/downgrading meta to v4 on an open handle.
        db.conn
            .execute(
                "UPDATE meta SET value = '4' WHERE key = 'schema_version'",
                [],
            )
            .unwrap();
        db.check_schema().unwrap();
        let ver: String = db
            .conn
            .query_row(
                "SELECT value FROM meta WHERE key = 'schema_version'",
                [],
                |r| r.get(0),
            )
            .unwrap();
        assert_eq!(ver, SCHEMA_VERSION);
    }

    #[test]
    fn apply_scan_batch_refuses_to_downgrade_newer_schema() {
        let mut db = Database::open_in_memory().unwrap();
        db.conn
            .execute(
                "UPDATE meta SET value = '99' WHERE key = 'schema_version'",
                [],
            )
            .unwrap();

        let err = db.apply_scan_batch(&[], &[], "/repo", 1).unwrap_err();
        assert!(
            err.to_string().contains("upgraded to schema version 99"),
            "unexpected error: {err}"
        );

        let ver: String = db
            .conn
            .query_row(
                "SELECT value FROM meta WHERE key = 'schema_version'",
                [],
                |r| r.get(0),
            )
            .unwrap();
        assert_eq!(ver, "99");
    }

    #[test]
    fn resolves_js_ts_cross_language_calls_and_node_imports() {
        let mut db = Database::open_in_memory().unwrap();

        let js_helper = PendingFileUpdate {
            path: "src/legacy.js".to_string(),
            lang: Language::JavaScript,
            mtime_ns: 1,
            size_bytes: 50,
            line_count: 3,
            extracted: ExtractedFile {
                symbols: vec![make_sym(SymbolKind::Function, "legacySum", "legacySum", 1, 3)],
                edges: vec![],
                ..Default::default()
            },
        };
        let ts_utils = PendingFileUpdate {
            path: "src/utils.ts".to_string(),
            lang: Language::TypeScript,
            mtime_ns: 1,
            size_bytes: 50,
            line_count: 3,
            extracted: ExtractedFile {
                symbols: vec![make_sym(SymbolKind::Function, "formatVal", "formatVal", 1, 3)],
                edges: vec![],
                ..Default::default()
            },
        };
        let ts_utils_dts = PendingFileUpdate {
            path: "src/utils.d.ts".to_string(),
            lang: Language::TypeScript,
            mtime_ns: 1,
            size_bytes: 30,
            line_count: 1,
            extracted: ExtractedFile {
                symbols: vec![ExtractedSymbol {
                    parent_index: None,
                    kind: SymbolKind::Function,
                    name: "formatVal".to_string(),
                    qualified_name: "formatVal".to_string(),
                    signature: "declare function formatVal()".to_string(),
                    doc: String::new(),
                    start_line: 1,
                    end_line: 1,
                    is_declaration: true,
                }],
                edges: vec![],
                ..Default::default()
            },
        };
        let tsx_barrel = PendingFileUpdate {
            path: "src/components/index.tsx".to_string(),
            lang: Language::TypeScript,
            mtime_ns: 1,
            size_bytes: 40,
            line_count: 3,
            extracted: ExtractedFile {
                symbols: vec![make_sym(SymbolKind::Function, "Card", "Card", 1, 3)],
                edges: vec![],
                ..Default::default()
            },
        };
        let other_nope = PendingFileUpdate {
            path: "other/nope.ts".to_string(),
            lang: Language::TypeScript,
            mtime_ns: 1,
            size_bytes: 20,
            line_count: 1,
            extracted: ExtractedFile {
                symbols: vec![],
                edges: vec![],
                ..Default::default()
            },
        };
        let app_ts = PendingFileUpdate {
            path: "src/app.ts".to_string(),
            lang: Language::TypeScript,
            mtime_ns: 1,
            size_bytes: 120,
            line_count: 10,
            extracted: ExtractedFile {
                symbols: vec![make_sym(SymbolKind::Function, "main", "main", 1, 10)],
                edges: vec![
                    ExtractedEdge {
                        src_symbol_index: Some(0),
                        dst_name: "legacySum".to_string(),
                        kind: EdgeKind::Calls,
                        line: 5,
                        receiver: None,
                    },
                    ExtractedEdge {
                        src_symbol_index: Some(0),
                        dst_name: "formatVal".to_string(),
                        kind: EdgeKind::Calls,
                        line: 6,
                        receiver: None,
                    },
                    ExtractedEdge {
                        src_symbol_index: None,
                        dst_name: "./utils".to_string(),
                        kind: EdgeKind::IncludesFile,
                        line: 1,
                        receiver: None,
                    },
                    ExtractedEdge {
                        src_symbol_index: None,
                        dst_name: "./utils.js".to_string(),
                        kind: EdgeKind::IncludesFile,
                        line: 2,
                        receiver: None,
                    },
                    ExtractedEdge {
                        src_symbol_index: None,
                        dst_name: "./components".to_string(),
                        kind: EdgeKind::IncludesFile,
                        line: 3,
                        receiver: None,
                    },
                    ExtractedEdge {
                        src_symbol_index: None,
                        dst_name: "./nope".to_string(),
                        kind: EdgeKind::IncludesFile,
                        line: 4,
                        receiver: None,
                    },
                ],
                ..Default::default()
            },
        };

        db.apply_scan_batch(
            &[js_helper, ts_utils, ts_utils_dts, tsx_barrel, other_nope, app_ts],
            &[],
            "/repo",
            1,
        )
        .unwrap();

        let main_sym = db.find_symbols_by_name("main", None).unwrap().remove(0);
        let legacy_sym = db.find_symbols_by_name("legacySum", None).unwrap().remove(0);
        let fmt_impl = db
            .find_symbols_by_name("formatVal", Some("src/utils.ts"))
            .unwrap()
            .remove(0);
        let out_calls = db.outgoing_edges_for_symbol(main_sym.id).unwrap();
        let legacy_edge = out_calls.iter().find(|e| e.dst_name == "legacySum").unwrap();
        assert_eq!(legacy_edge.confidence, Confidence::Exact);
        assert_eq!(legacy_edge.dst_symbol_id, Some(legacy_sym.id));

        let fmt_edge = out_calls.iter().find(|e| e.dst_name == "formatVal").unwrap();
        assert_eq!(fmt_edge.confidence, Confidence::Exact);
        assert_eq!(fmt_edge.dst_symbol_id, Some(fmt_impl.id));

        let app_fid = db.get_all_files().unwrap()["src/app.ts"].id;
        let mut inc_stmt = db
            .conn
            .prepare(
                "SELECT e.dst_name, f.path, e.confidence
                 FROM edges e
                 LEFT JOIN files f ON f.id = e.dst_file_id
                 WHERE e.src_file_id = ?1 AND e.kind = 'includes_file'",
            )
            .unwrap();
        let incs: HashMap<String, (Option<String>, String)> = inc_stmt
            .query_map(params![app_fid], |r| {
                Ok((
                    r.get::<_, String>(0)?,
                    (r.get::<_, Option<String>>(1)?, r.get::<_, String>(2)?),
                ))
            })
            .unwrap()
            .map(|r| r.unwrap())
            .collect();

        assert_eq!(incs["./utils"], (Some("src/utils.ts".to_string()), "exact".to_string()));
        assert_eq!(incs["./utils.js"], (Some("src/utils.ts".to_string()), "exact".to_string()));
        assert_eq!(
            incs["./components"],
            (Some("src/components/index.tsx".to_string()), "exact".to_string())
        );
        assert_eq!(incs["./nope"], (None, "unresolved".to_string()));
    }

    #[test]
    fn js_ts_root_index_resolution_and_external_import_isolation() {
        let mut db = Database::open_in_memory().unwrap();

        let root_index = PendingFileUpdate {
            path: "index.js".to_string(),
            lang: Language::JavaScript,
            mtime_ns: 1,
            size_bytes: 30,
            line_count: 2,
            extracted: ExtractedFile {
                symbols: vec![make_sym(SymbolKind::Function, "debug", "debug", 1, 2)],
                edges: vec![],
                ..Default::default()
            },
        };
        let root_a = PendingFileUpdate {
            path: "a.js".to_string(),
            lang: Language::JavaScript,
            mtime_ns: 1,
            size_bytes: 60,
            line_count: 4,
            extracted: ExtractedFile {
                symbols: vec![],
                edges: vec![
                    ExtractedEdge {
                        src_symbol_index: None,
                        dst_name: ".".to_string(),
                        kind: EdgeKind::IncludesFile,
                        line: 1,
                        receiver: None,
                    },
                    ExtractedEdge {
                        src_symbol_index: None,
                        dst_name: "./".to_string(),
                        kind: EdgeKind::IncludesFile,
                        line: 2,
                        receiver: None,
                    },
                    ExtractedEdge {
                        src_symbol_index: None,
                        dst_name: "..".to_string(),
                        kind: EdgeKind::IncludesFile,
                        line: 3,
                        receiver: None,
                    },
                    ExtractedEdge {
                        src_symbol_index: None,
                        dst_name: "debug".to_string(),
                        kind: EdgeKind::Imports,
                        line: 4,
                        receiver: None,
                    },
                ],
                ..Default::default()
            },
        };
        let test_unit = PendingFileUpdate {
            path: "test/unit.js".to_string(),
            lang: Language::JavaScript,
            mtime_ns: 1,
            size_bytes: 40,
            line_count: 2,
            extracted: ExtractedFile {
                symbols: vec![],
                edges: vec![
                    ExtractedEdge {
                        src_symbol_index: None,
                        dst_name: "..".to_string(),
                        kind: EdgeKind::IncludesFile,
                        line: 1,
                        receiver: None,
                    },
                    ExtractedEdge {
                        src_symbol_index: None,
                        dst_name: "../".to_string(),
                        kind: EdgeKind::IncludesFile,
                        line: 2,
                        receiver: None,
                    },
                ],
                ..Default::default()
            },
        };

        db.apply_scan_batch(&[root_index, root_a, test_unit], &[], "/repo", 1)
            .unwrap();

        let files = db.get_all_files().unwrap();
        let mut stmt = db
            .conn
            .prepare(
                "SELECT e.dst_name, e.kind, f.path, e.dst_symbol_id, e.confidence
                 FROM edges e
                 LEFT JOIN files f ON f.id = e.dst_file_id
                 WHERE e.src_file_id = ?1",
            )
            .unwrap();

        let a_edges: HashMap<(String, String), (Option<String>, Option<i64>, String)> = stmt
            .query_map(params![files["a.js"].id], |r| {
                Ok((
                    (r.get::<_, String>(0)?, r.get::<_, String>(1)?),
                    (
                        r.get::<_, Option<String>>(2)?,
                        r.get::<_, Option<i64>>(3)?,
                        r.get::<_, String>(4)?,
                    ),
                ))
            })
            .unwrap()
            .map(|r| r.unwrap())
            .collect();

        assert_eq!(
            a_edges[&(".".to_string(), "includes_file".to_string())],
            (Some("index.js".to_string()), None, "exact".to_string())
        );
        assert_eq!(
            a_edges[&("./".to_string(), "includes_file".to_string())],
            (Some("index.js".to_string()), None, "exact".to_string())
        );
        assert_eq!(
            a_edges[&("..".to_string(), "includes_file".to_string())],
            (None, None, "unresolved".to_string())
        );
        assert_eq!(
            a_edges[&("debug".to_string(), "imports".to_string())],
            (None, None, "unresolved".to_string())
        );

        let u_edges: HashMap<String, (Option<String>, String)> = stmt
            .query_map(params![files["test/unit.js"].id], |r| {
                Ok((
                    r.get::<_, String>(0)?,
                    (r.get::<_, Option<String>>(2)?, r.get::<_, String>(4)?),
                ))
            })
            .unwrap()
            .map(|r| r.unwrap())
            .collect();

        assert_eq!(
            u_edges[".."],
            (Some("index.js".to_string()), "exact".to_string())
        );
        assert_eq!(
            u_edges["../"],
            (Some("index.js".to_string()), "exact".to_string())
        );
    }

    #[test]
    fn resolves_rust_module_qualified_calls_full_and_incremental() {
        let mut db = Database::open_in_memory().unwrap();

        let query_rs = PendingFileUpdate {
            path: "src/query.rs".to_string(),
            lang: Language::Rust,
            mtime_ns: 1,
            size_bytes: 50,
            line_count: 5,
            extracted: ExtractedFile {
                symbols: vec![make_sym(
                    SymbolKind::Function,
                    "cmd_diff_impact",
                    "cmd_diff_impact",
                    1,
                    5,
                )],
                edges: vec![],
                ..Default::default()
            },
        };
        let extract_mod = PendingFileUpdate {
            path: "src/extract/mod.rs".to_string(),
            lang: Language::Rust,
            mtime_ns: 1,
            size_bytes: 50,
            line_count: 5,
            extracted: ExtractedFile {
                symbols: vec![make_sym(
                    SymbolKind::Function,
                    "extract_file",
                    "extract_file",
                    1,
                    5,
                )],
                edges: vec![],
                ..Default::default()
            },
        };
        let other_rs = PendingFileUpdate {
            path: "src/other.rs".to_string(),
            lang: Language::Rust,
            mtime_ns: 1,
            size_bytes: 50,
            line_count: 5,
            extracted: ExtractedFile {
                symbols: vec![make_sym(SymbolKind::Method, "missing", "Bar::missing", 1, 5)],
                edges: vec![],
                ..Default::default()
            },
        };
        let main_rs = PendingFileUpdate {
            path: "src/main.rs".to_string(),
            lang: Language::Rust,
            mtime_ns: 1,
            size_bytes: 80,
            line_count: 10,
            extracted: ExtractedFile {
                symbols: vec![make_sym(SymbolKind::Function, "main", "main", 1, 10)],
                edges: vec![
                    ExtractedEdge {
                        src_symbol_index: Some(0),
                        dst_name: "query::cmd_diff_impact".to_string(),
                        kind: EdgeKind::Calls,
                        line: 3,
                        receiver: None,
                    },
                    ExtractedEdge {
                        src_symbol_index: Some(0),
                        dst_name: "extract::extract_file".to_string(),
                        kind: EdgeKind::Calls,
                        line: 4,
                        receiver: None,
                    },
                    ExtractedEdge {
                        src_symbol_index: Some(0),
                        dst_name: "Foo::missing".to_string(),
                        kind: EdgeKind::Calls,
                        line: 5,
                        receiver: None,
                    },
                ],
                ..Default::default()
            },
        };

        // Full resolution on initial batch.
        db.apply_scan_batch(&[query_rs, extract_mod, other_rs, main_rs], &[], "/repo", 1)
            .unwrap();

        let main_sym = db.find_symbols_by_name("main", None).unwrap().remove(0);
        let q_sym = db
            .find_symbols_by_name("cmd_diff_impact", None)
            .unwrap()
            .remove(0);
        let ex_sym = db
            .find_symbols_by_name("extract_file", None)
            .unwrap()
            .remove(0);

        let check = |db: &Database| {
            let calls = db.outgoing_edges_for_symbol(main_sym.id).unwrap();
            let q_edge = calls
                .iter()
                .find(|e| e.dst_name == "query::cmd_diff_impact")
                .unwrap();
            assert_eq!(q_edge.confidence, Confidence::Exact);
            assert_eq!(q_edge.dst_symbol_id, Some(q_sym.id));

            let ex_edge = calls
                .iter()
                .find(|e| e.dst_name == "extract::extract_file")
                .unwrap();
            assert_eq!(ex_edge.confidence, Confidence::Exact);
            assert_eq!(ex_edge.dst_symbol_id, Some(ex_sym.id));

            let foo_edge = calls
                .iter()
                .find(|e| e.dst_name == "Foo::missing")
                .unwrap();
            assert_eq!(foo_edge.confidence, Confidence::Unresolved);
            assert_eq!(foo_edge.dst_symbol_id, None);
        };
        check(&db);

        // Add more files so updating 1 file triggers incremental resolution (<25%).
        let mut fillers = Vec::new();
        for i in 0..6 {
            fillers.push(PendingFileUpdate {
                path: format!("src/f{i}.rs"),
                lang: Language::Rust,
                mtime_ns: 1,
                size_bytes: 10,
                line_count: 1,
                extracted: ExtractedFile {
                    symbols: vec![],
                    edges: vec![],
                    ..Default::default()
                },
            });
        }
        db.apply_scan_batch(&fillers, &[], "/repo", 2).unwrap();

        // Incremental update of `src/query.rs` must re-link `query::cmd_diff_impact`.
        let query_rs_v2 = PendingFileUpdate {
            path: "src/query.rs".to_string(),
            lang: Language::Rust,
            mtime_ns: 2,
            size_bytes: 60,
            line_count: 6,
            extracted: ExtractedFile {
                symbols: vec![make_sym(
                    SymbolKind::Function,
                    "cmd_diff_impact",
                    "cmd_diff_impact",
                    1,
                    6,
                )],
                edges: vec![],
                ..Default::default()
            },
        };
        db.apply_scan_batch(&[query_rs_v2], &[], "/repo", 3).unwrap();
        let new_q_sym = db
            .find_symbols_by_name("cmd_diff_impact", None)
            .unwrap()
            .remove(0);
        let calls = db.outgoing_edges_for_symbol(main_sym.id).unwrap();
        let q_edge = calls
            .iter()
            .find(|e| e.dst_name == "query::cmd_diff_impact")
            .unwrap();
        assert_eq!(q_edge.confidence, Confidence::Exact);
        assert_eq!(q_edge.dst_symbol_id, Some(new_q_sym.id));
    }

    #[test]
    fn incoming_edge_lookups_use_the_name_index() {
        let db = Database::open_in_memory().unwrap();
        for (sql, params) in [(INCOMING_EDGES_SQL, 4), (REMOVED_SYMBOL_EDGES_SQL, 8)] {
            let mut stmt = db.conn.prepare(&format!("EXPLAIN QUERY PLAN {sql}")).unwrap();
            let args = vec!["x"; params];
            let plan: Vec<String> = stmt
                .query_map(rusqlite::params_from_iter(args), |r| r.get(3))
                .unwrap()
                .collect::<rusqlite::Result<_>>()
                .unwrap();
            let plan = plan.join("\n");
            assert!(plan.contains("idx_edges_dst_name"), "{plan}");
            assert!(!plan.contains("idx_edges_kind") && !plan.contains("SCAN e"), "{plan}");
        }
    }

    #[test]
    fn rust_std_and_inline_module_calls_resolve_to_the_right_file() {
        let dir = std::env::temp_dir().join(format!("cairn-rust-mods-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src/deep")).unwrap();
        for (path, source) in [
            ("src/lib.rs", "pub fn helper() {}\npub fn root() {}\n"),
            ("src/fs.rs", "pub fn read() {}\n"),
            ("src/error.rs", "pub fn build() {}\n"),
            (
                "src/work.rs",
                "use std::fs;\npub fn helper() {}\nmod error { pub fn build() {} }\n\
                 pub fn go() {\n    fs::read();\n    std::fs::read();\n    crate::fs::read();\n    \
                 error::build();\n    super::root();\n}\n\
                 mod tests {\n    fn t() { super::helper(); super::super::root(); }\n}\n",
            ),
            ("src/deep/inner.rs", "pub fn e() { super::super::root(); }\n"),
        ] {
            std::fs::write(dir.join(path), source).unwrap();
        }
        let mut db = Database::open_in_memory().unwrap();
        crate::scanner::scan_repo(&dir, &mut db, false).unwrap();

        let mut stmt = db
            .conn
            .prepare(
                "SELECT e.line, e.dst_name, f.path, e.confidence FROM edges e
                 JOIN files sf ON sf.id = e.src_file_id
                 LEFT JOIN symbols s ON s.id = e.dst_symbol_id
                 LEFT JOIN files f ON f.id = s.file_id
                 WHERE e.kind = 'calls' ORDER BY sf.path DESC, e.id",
            )
            .unwrap();
        let rows: Vec<(u32, String, Option<String>, String)> = stmt
            .query_map([], |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?)))
            .unwrap()
            .collect::<rusqlite::Result<_>>()
            .unwrap();
        let got: Vec<(u32, &str, Option<&str>, &str)> =
            rows.iter().map(|(l, n, p, c)| (*l, n.as_str(), p.as_deref(), c.as_str())).collect();
        assert_eq!(
            got,
            vec![
                (5, "std::fs::read", None, "unresolved"),
                (6, "std::fs::read", None, "unresolved"),
                (7, "fs::read", Some("src/fs.rs"), "exact"),
                (8, "self::error::build", Some("src/work.rs"), "exact"),
                (9, "super::root", Some("src/lib.rs"), "exact"),
                (12, "self::helper", Some("src/work.rs"), "exact"),
                (12, "super::root", Some("src/lib.rs"), "exact"),
                (1, "super::super::root", Some("src/lib.rs"), "exact"),
            ]
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn cache_dir_falls_back_to_localappdata_and_userprofile() {
        use std::ffi::OsStr;
        let xdg = Some(OsStr::new("/xdg"));
        let home = Some(OsStr::new("/home/u"));
        let local = Some(OsStr::new("/localappdata"));
        let profile = Some(OsStr::new("/userprofile"));

        assert_eq!(
            resolve_cache_base_from_vars(xdg, home, local, profile).unwrap(),
            PathBuf::from("/xdg")
        );
        assert_eq!(
            resolve_cache_base_from_vars(Some(OsStr::new("")), home, local, profile).unwrap(),
            PathBuf::from("/home/u").join(".cache")
        );
        assert_eq!(
            resolve_cache_base_from_vars(None, None, local, profile).unwrap(),
            PathBuf::from("/localappdata")
        );
        assert_eq!(
            resolve_cache_base_from_vars(None, None, Some(OsStr::new("")), profile).unwrap(),
            PathBuf::from("/userprofile").join(".cache")
        );
        assert!(resolve_cache_base_from_vars(None, None, None, None).is_err());
    }

    #[test]
    fn migrates_v8_to_v9_in_place_preserving_symbols_and_mtime() {
        let dir = std::env::temp_dir().join(format!("cairn-db-v8-v9-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let db_path = dir.join("index.db");

        {
            let mut db = Database::open(&db_path).unwrap();
            let f = ExtractedFile {
                symbols: vec![make_sym(SymbolKind::Function, "keep_me", "keep_me", 1, 3)],
                edges: vec![],
                ..Default::default()
            };
            db.replace_file_data("src/a.wgsl", Language::Wgsl, 123456, 42, 3, &f)
                .unwrap();
            db.set_meta("schema_version", "8").unwrap();
        }

        let db = Database::open(&db_path).unwrap();
        let version: String = db
            .conn
            .query_row(
                "SELECT value FROM meta WHERE key = 'schema_version'",
                [],
                |r| r.get(0),
            )
            .unwrap();
        assert_eq!(version, SCHEMA_VERSION);

        let files = db.get_all_files().unwrap();
        let kept = files.get("src/a.wgsl").expect("existing file preserved");
        assert_eq!(kept.mtime_ns, 123456);
        assert_eq!(kept.size_bytes, 42);
        let syms = db.find_symbols_by_name("keep_me", None).unwrap();
        assert_eq!(syms.len(), 1);

        let _ = std::fs::remove_dir_all(&dir);
    }

    /// `(file, line, callee, confidence, linked symbol)` of every call.
    fn call_links(db: &Database) -> Vec<(String, u32, String, String, Option<String>)> {
        let mut stmt = db
            .conn
            .prepare(
                "SELECT f.path, e.line, e.dst_name, e.confidence, tf.path || ':' || s.qualified_name
                 FROM edges e
                 JOIN files f ON f.id = e.src_file_id
                 LEFT JOIN symbols s ON s.id = e.dst_symbol_id
                 LEFT JOIN files tf ON tf.id = s.file_id
                 WHERE e.kind = 'calls'
                 ORDER BY f.path, e.line, e.dst_name",
            )
            .unwrap();
        stmt.query_map([], |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?, r.get(4)?)))
            .unwrap()
            .collect::<rusqlite::Result<Vec<_>>>()
            .unwrap()
    }

    const PY_MOTION: &str =
        "class Motion:\n    def at(self, t):\n        return t\n\n    def compile(self):\n        pass\n\n\
        def loads(s):\n    return s\n";
    const PY_USE: &str = "import json\nimport numpy as np\nfrom pkg import Motion, motion\n\
        def use(m, s):\n    np.add.at(s)\n    json.loads(s)\n    m.at(1)\n    Motion.at(m, 1)\n    \
        motion.loads(s)\n    Motion()\n    motion.missing.at()\n    \
        compile(s)\n\ndef call(at):\n    at(1)\n";

    #[test]
    fn python_calls_link_only_to_what_they_are_made_on() {
        let dir = std::env::temp_dir().join(format!("cairn-py-recv-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("pkg")).unwrap();
        let write = |path: &str, text: &str| std::fs::write(dir.join(path), text).unwrap();
        write("pkg/__init__.py", "from .motion import Motion\n");
        write("pkg/motion.py", PY_MOTION);
        write("use.py", PY_USE);
        // Enough unrelated files for the next scans to be incremental.
        for i in 0..12 {
            write(&format!("pkg/other_{i}.py"), &format!("def other_{i}():\n    return 1\n"));
        }

        let mut db = Database::open_in_memory().unwrap();
        crate::scanner::scan_repo(&dir, &mut db, false).unwrap();
        let link = |line, name: &str, confidence: &str, target: Option<&str>| {
            (
                "use.py".to_string(),
                line,
                name.to_string(),
                confidence.to_string(),
                target.map(str::to_string),
            )
        };
        let at = Some("pkg/motion.py:Motion::at");
        let initial = vec![
            link(5, "at", "external", None),
            link(6, "loads", "external", None),
            link(7, "at", "ambiguous", at),
            link(8, "at", "exact", at),
            link(9, "loads", "exact", Some("pkg/motion.py:loads")),
            link(10, "Motion", "exact", Some("pkg/motion.py:Motion")),
            link(11, "at", "ambiguous", at),
            // Bare names: a Python built-in, then a parameter.
            link(12, "compile", "external", None),
            link(15, "at", "ambiguous", at),
        ];
        assert_eq!(call_links(&db), initial);

        // External calls are not listed as callers, even as unresolved ones.
        let callers = |db: &Database, name: &str| -> Vec<u32> {
            let sym = db.find_symbols_by_name(name, Some("pkg/motion.py")).unwrap();
            db.incoming_edges_for_symbol(&sym[0]).unwrap().iter().map(|e| e.line).collect()
        };
        assert_eq!(callers(&db, "at"), vec![7, 8, 11, 15]);
        assert!(callers(&db, "compile").is_empty());
        assert_eq!(callers(&db, "loads"), vec![9]);

        // A module of the same name appears in the project, then goes away.
        write("json.py", "def loads(s):\n    return s\n");
        crate::scanner::scan_repo(&dir, &mut db, false).unwrap();
        let shadowed = call_links(&db);
        assert_eq!(shadowed[1], link(6, "loads", "exact", Some("json.py:loads")));
        assert_eq!(shadowed[4], link(9, "loads", "exact", Some("pkg/motion.py:loads")));
        db.resolve_edges().unwrap();
        assert_eq!(call_links(&db), shadowed);

        // The new module does not define the name: the call is no longer external, only a guess.
        write("json.py", "def dumps(s):\n    return s  # changed\n");
        crate::scanner::scan_repo(&dir, &mut db, false).unwrap();
        let guessed = call_links(&db);
        assert_eq!(guessed[1], link(6, "loads", "ambiguous", Some("pkg/motion.py:loads")));
        db.resolve_edges().unwrap();
        assert_eq!(call_links(&db), guessed);

        std::fs::remove_file(dir.join("json.py")).unwrap();
        crate::scanner::scan_repo(&dir, &mut db, false).unwrap();
        assert_eq!(call_links(&db), initial);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn migrating_v9_to_v10_relinks_python_calls_on_next_scan() {
        let dir = std::env::temp_dir().join(format!("cairn-mig-v9-v10-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let repo = dir.join("repo");
        std::fs::create_dir_all(repo.join("pkg")).unwrap();
        std::fs::write(repo.join("pkg/motion.py"), PY_MOTION).unwrap();
        std::fs::write(repo.join("use.py"), PY_USE).unwrap();
        std::fs::write(repo.join("a.wgsl"), "fn keep() {}\n").unwrap();
        let db_path = dir.join("v9.db");
        let shader_mtime = {
            let mut db = Database::open(&db_path).unwrap();
            crate::scanner::scan_repo(&repo, &mut db, false).unwrap();
            // What v9 stored: no receiver, and a link made from the name alone.
            db.conn
                .execute_batch(
                    "DROP TABLE types;
                     DROP INDEX idx_edges_receiver;
                     ALTER TABLE edges DROP COLUMN receiver;
                     UPDATE edges SET confidence = 'exact',
                         dst_symbol_id = (SELECT id FROM symbols WHERE qualified_name = 'Motion::at')
                     WHERE dst_name = 'at';
                     UPDATE meta SET value = '9' WHERE key = 'schema_version';",
                )
                .unwrap();
            db.get_all_files().unwrap()["a.wgsl"].mtime_ns
        };

        let mut db = Database::open(&db_path).unwrap();
        assert!(schema_is_current(&db.conn).unwrap());
        let files = db.get_all_files().unwrap();
        assert_eq!(files["use.py"].mtime_ns, -1);
        assert_eq!(files["a.wgsl"].mtime_ns, shader_mtime);

        crate::scanner::scan_repo(&repo, &mut db, false).unwrap();
        let links = call_links(&db);
        assert_eq!((links[0].1, links[0].3.as_str()), (5, "external"), "{links:?}");

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn migrating_v11_to_v12_relinks_rust_calls_on_next_scan() {
        let dir = std::env::temp_dir().join(format!("cairn-mig-v11-v12-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let repo = dir.join("repo");
        std::fs::create_dir_all(repo.join("src")).unwrap();
        std::fs::write(repo.join("Cargo.toml"), "[package]\nname = \"game\"\n").unwrap();
        std::fs::write(
            repo.join("src/lib.rs"),
            "pub struct Motion;\nimpl Motion { pub fn at(&self) {} }\n\
             fn go(m: &game::Motion, s: &str) {\n    m.at();\n    s.at();\n}\n",
        )
        .unwrap();
        std::fs::write(repo.join("a.zig"), "fn keep() void {}\n").unwrap();
        let db_path = dir.join("v11.db");
        let zig_mtime = {
            let mut db = Database::open(&db_path).unwrap();
            crate::scanner::scan_repo(&repo, &mut db, false).unwrap();
            // What v11 stored: no package, no type, and links made from the name alone.
            db.conn
                .execute_batch(
                    "DROP TABLE packages;
                     DROP INDEX idx_types_name;
                     DELETE FROM types;
                     UPDATE edges SET confidence = 'exact', receiver = NULL,
                         dst_symbol_id = (SELECT id FROM symbols WHERE qualified_name = 'Motion::at')
                     WHERE dst_name = 'at';
                     UPDATE meta SET value = '11' WHERE key = 'schema_version';",
                )
                .unwrap();
            db.get_all_files().unwrap()["a.zig"].mtime_ns
        };

        let mut db = Database::open(&db_path).unwrap();
        assert!(schema_is_current(&db.conn).unwrap());
        let files = db.get_all_files().unwrap();
        assert_eq!(files["src/lib.rs"].mtime_ns, -1);
        assert_eq!(files["a.zig"].mtime_ns, zig_mtime);

        crate::scanner::scan_repo(&repo, &mut db, false).unwrap();
        let links: Vec<_> = call_links(&db).into_iter().map(|l| (l.1, l.3)).collect();
        assert_eq!(links, [(4, "exact".to_string()), (5, "external".to_string())]);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn migrating_v12_to_v13_relinks_cpp_calls_on_next_scan() {
        let dir = std::env::temp_dir().join(format!("cairn-mig-v12-v13-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let repo = dir.join("repo");
        std::fs::create_dir_all(&repo).unwrap();
        std::fs::write(
            repo.join("a.cpp"),
            "struct Motion { void at() {} };\n\
             void go(Motion& m, std::string& s) {\n    m.at();\n    s.at();\n}\n",
        )
        .unwrap();
        std::fs::write(repo.join("a.rs"), "fn keep() {}\n").unwrap();
        let db_path = dir.join("v12.db");
        let rust_mtime = {
            let mut db = Database::open(&db_path).unwrap();
            crate::scanner::scan_repo(&repo, &mut db, false).unwrap();
            // What v12 stored: links made from the name alone.
            db.conn
                .execute_batch(
                    "DELETE FROM types;
                     UPDATE edges SET confidence = 'exact', receiver = NULL,
                         dst_symbol_id = (SELECT id FROM symbols WHERE qualified_name = 'Motion::at')
                     WHERE dst_name = 'at';
                     UPDATE meta SET value = '12' WHERE key = 'schema_version';",
                )
                .unwrap();
            db.get_all_files().unwrap()["a.rs"].mtime_ns
        };

        let mut db = Database::open(&db_path).unwrap();
        assert!(schema_is_current(&db.conn).unwrap());
        let files = db.get_all_files().unwrap();
        assert_eq!(files["a.cpp"].mtime_ns, -1);
        assert_eq!(files["a.rs"].mtime_ns, rust_mtime);

        crate::scanner::scan_repo(&repo, &mut db, false).unwrap();
        let links: Vec<_> = call_links(&db).into_iter().map(|l| (l.1, l.3)).collect();
        assert_eq!(links, [(3, "exact".to_string()), (4, "external".to_string())]);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn migrating_v13_to_v14_relinks_js_calls_on_next_scan() {
        let dir = std::env::temp_dir().join(format!("cairn-mig-v13-v14-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let repo = dir.join("repo");
        std::fs::create_dir_all(&repo).unwrap();
        std::fs::write(
            repo.join("a.js"),
            "import { Motion } from './motion';\nimport np from 'numpy';\n\
             export function go() {\n    new Motion().at();\n    np.at();\n}\n",
        )
        .unwrap();
        std::fs::write(repo.join("motion.ts"), "export class Motion { at() {} }\n").unwrap();
        std::fs::write(repo.join("a.rs"), "fn keep() {}\n").unwrap();
        let db_path = dir.join("v13.db");
        let rust_mtime = {
            let mut db = Database::open(&db_path).unwrap();
            crate::scanner::scan_repo(&repo, &mut db, false).unwrap();
            // What v13 stored: links made from the name alone.
            db.conn
                .execute_batch(
                    "DELETE FROM types;
                     UPDATE edges SET confidence = 'exact', receiver = NULL,
                         dst_symbol_id = (SELECT id FROM symbols WHERE qualified_name = 'Motion::at')
                     WHERE dst_name = 'at';
                     UPDATE meta SET value = '13' WHERE key = 'schema_version';",
                )
                .unwrap();
            db.get_all_files().unwrap()["a.rs"].mtime_ns
        };

        let mut db = Database::open(&db_path).unwrap();
        assert!(schema_is_current(&db.conn).unwrap());
        let files = db.get_all_files().unwrap();
        assert_eq!(files["a.js"].mtime_ns, -1);
        assert_eq!(files["motion.ts"].mtime_ns, -1);
        assert_eq!(files["a.rs"].mtime_ns, rust_mtime);

        crate::scanner::scan_repo(&repo, &mut db, false).unwrap();
        let mut links: Vec<_> = call_links(&db).into_iter().map(|l| (l.1, l.3)).collect();
        links.dedup();
        assert_eq!(links, [(4, "exact".to_string()), (5, "external".to_string())]);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn migrating_v14_to_v15_relinks_ts_calls_on_next_scan() {
        let dir = std::env::temp_dir().join(format!("cairn-mig-v14-v15-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let repo = dir.join("repo");
        std::fs::create_dir_all(&repo).unwrap();
        std::fs::write(
            repo.join("a.ts"),
            "import { Motion } from './motion';\nimport np from 'numpy';\n\
             export function go() {\n    new Motion().at();\n    np.at();\n}\n",
        )
        .unwrap();
        std::fs::write(repo.join("motion.js"), "export class Motion { at() {} }\n").unwrap();
        std::fs::write(repo.join("a.rs"), "fn keep() {}\n").unwrap();
        let db_path = dir.join("v14.db");
        let rust_mtime = {
            let mut db = Database::open(&db_path).unwrap();
            crate::scanner::scan_repo(&repo, &mut db, false).unwrap();
            // What v14 stored: links made from the name alone.
            db.conn
                .execute_batch(
                    "DELETE FROM types;
                     UPDATE edges SET confidence = 'exact', receiver = NULL,
                         dst_symbol_id = (SELECT id FROM symbols WHERE qualified_name = 'Motion::at')
                     WHERE dst_name = 'at';
                     UPDATE meta SET value = '14' WHERE key = 'schema_version';",
                )
                .unwrap();
            db.get_all_files().unwrap()["a.rs"].mtime_ns
        };

        let mut db = Database::open(&db_path).unwrap();
        assert!(schema_is_current(&db.conn).unwrap());
        let files = db.get_all_files().unwrap();
        assert_eq!(files["a.ts"].mtime_ns, -1);
        assert_eq!(files["motion.js"].mtime_ns, -1);
        assert_eq!(files["a.rs"].mtime_ns, rust_mtime);

        crate::scanner::scan_repo(&repo, &mut db, false).unwrap();
        let mut links: Vec<_> = call_links(&db).into_iter().map(|l| (l.1, l.3)).collect();
        links.dedup();
        assert_eq!(links, [(4, "exact".to_string()), (5, "external".to_string())]);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn resolves_zig_module_calls_and_glsl_includes_full_and_incremental() {
        let dir = std::env::temp_dir().join(format!("cairn-zig-glsl-db-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).unwrap();
        std::fs::create_dir_all(dir.join("shaders")).unwrap();

        std::fs::write(
            dir.join("src/chunk.zig"),
            "pub fn flush() void {}\n",
        )
        .unwrap();
        std::fs::write(
            dir.join("src/main.zig"),
            "const ch = @import(\"chunk.zig\");\n\
             const S = @embedFile(\"../shaders/voxel.frag\");\n\
             pub fn main() void {\n\
                 _ = S;\n\
                 ch.flush();\n\
             }\n",
        )
        .unwrap();
        std::fs::write(
            dir.join("shaders/noise.glsl"),
            "#version 450\nfloat fbm3d(vec3 p) { return p.x; }\n",
        )
        .unwrap();
        std::fs::write(
            dir.join("shaders/voxel.frag"),
            "#version 450\n\
             #include \"noise.glsl\"\n\
             void main() {\n\
                 float v = fbm3d(vec3(0.0));\n\
                 gl_FragColor = vec4(v);\n\
             }\n",
        )
        .unwrap();

        let mut db = Database::open_in_memory().unwrap();
        crate::scanner::scan_repo(&dir, &mut db, false).unwrap();

        let flush_sym = db
            .find_symbols_by_name("flush", Some("src/chunk.zig"))
            .unwrap();
        assert_eq!(flush_sym.len(), 1);
        let flush_callers = db.incoming_edges_for_symbol(&flush_sym[0]).unwrap();
        assert!(
            flush_callers
                .iter()
                .any(|e| e.src_file_path == "src/main.zig" && e.confidence == Confidence::Exact),
            "expected exact Zig module caller: {flush_callers:?}"
        );

        let fbm_sym = db
            .find_symbols_by_name("fbm3d", Some("shaders/noise.glsl"))
            .unwrap();
        assert_eq!(fbm_sym.len(), 1);
        let fbm_callers = db.incoming_edges_for_symbol(&fbm_sym[0]).unwrap();
        assert!(
            fbm_callers.iter().any(|e| {
                e.src_file_path == "shaders/voxel.frag"
                    && matches!(e.confidence, Confidence::Local | Confidence::Exact)
            }),
            "expected GLSL cross-file caller: {fbm_callers:?}"
        );

        let noise_file = db.find_files_matching("shaders/noise.glsl").unwrap();
        let noise_incs = db.incoming_includes_for_file(noise_file[0].id).unwrap();
        assert!(
            noise_incs
                .iter()
                .any(|e| e.src_file_path == "shaders/voxel.frag"),
            "expected #include edge to noise.glsl: {noise_incs:?}"
        );

        // Incremental refresh: add a second Zig file with `chunk.zig` replaced/updated.
        std::fs::write(
            dir.join("src/chunk.zig"),
            "pub fn flush() void {}\npub fn rebuild() void {}\n",
        )
        .unwrap();
        std::fs::write(dir.join("src/other.zig"), "pub fn extra() void {}\n").unwrap();
        std::fs::write(dir.join("src/a.zig"), "pub fn a() void {}\n").unwrap();
        std::fs::write(dir.join("src/b.zig"), "pub fn b() void {}\n").unwrap();
        std::fs::write(dir.join("src/c.zig"), "pub fn c() void {}\n").unwrap();
        crate::scanner::scan_repo(&dir, &mut db, false).unwrap();

        std::fs::write(
            dir.join("src/main.zig"),
            "const ch = @import(\"chunk.zig\");\n\
             const S = @embedFile(\"../shaders/voxel.frag\");\n\
             pub fn main() void {\n\
                 _ = S;\n\
                 ch.flush();\n\
                 ch.rebuild();\n\
             }\n",
        )
        .unwrap();
        // Force mtime advance on fast filesystems by writing a tiny content diff.
        crate::scanner::scan_repo(&dir, &mut db, false).unwrap();
        let rebuild_sym = db
            .find_symbols_by_name("rebuild", Some("src/chunk.zig"))
            .unwrap();
        let rebuild_callers = db.incoming_edges_for_symbol(&rebuild_sym[0]).unwrap();
        assert!(
            rebuild_callers
                .iter()
                .any(|e| e.src_file_path == "src/main.zig" && e.confidence == Confidence::Exact),
            "expected incremental exact Zig module caller: {rebuild_callers:?}"
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn zig_module_name_handles_multibyte_paths_safely() {
        assert_eq!(zig_module_name_for_path("aé€"), None);
        assert_eq!(zig_module_name_for_path("src/é.zig"), Some("é"));
        assert_eq!(zig_module_name_for_path(".zig"), None);
    }
}
