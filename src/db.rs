use std::collections::HashMap;
use std::path::Path;

use anyhow::{Context, Result};
use rusqlite::{Connection, OptionalExtension, params};

use crate::model::{
    Confidence, EdgeKind, EdgeRecord, ExtractedFile, FileMeta, Language, SymbolKind, SymbolRecord,
};

pub struct Database {
    conn: Connection,
}

impl Database {
    pub fn open(db_path: &Path) -> Result<Self> {
        if let Some(parent) = db_path.parent()
            && !parent.as_os_str().is_empty()
        {
            std::fs::create_dir_all(parent)
                .with_context(|| format!("failed to create db directory {}", parent.display()))?;
        }
        let conn = Connection::open(db_path)
            .with_context(|| format!("failed to open sqlite db {}", db_path.display()))?;
        let db = Self { conn };
        db.configure_pragmas()?;
        db.init_schema()?;
        Ok(db)
    }

    pub fn open_in_memory() -> Result<Self> {
        let conn = Connection::open_in_memory().context("failed to open in-memory sqlite db")?;
        let db = Self { conn };
        db.configure_pragmas()?;
        db.init_schema()?;
        Ok(db)
    }

    fn configure_pragmas(&self) -> Result<()> {
        self.conn.execute_batch(
            "PRAGMA journal_mode = WAL;
             PRAGMA busy_timeout = 5000;
             PRAGMA foreign_keys = ON;
             PRAGMA synchronous = NORMAL;",
        )?;
        Ok(())
    }

    fn init_schema(&self) -> Result<()> {
        self.conn.execute_batch(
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
                 end_line INTEGER NOT NULL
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
                 confidence TEXT NOT NULL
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

             CREATE INDEX IF NOT EXISTS idx_symbols_file_id ON symbols(file_id);
             CREATE INDEX IF NOT EXISTS idx_symbols_name ON symbols(name);
             CREATE INDEX IF NOT EXISTS idx_symbols_qualified_name ON symbols(qualified_name);
             CREATE INDEX IF NOT EXISTS idx_edges_src_symbol_id ON edges(src_symbol_id);
             CREATE INDEX IF NOT EXISTS idx_edges_dst_symbol_id ON edges(dst_symbol_id);
             CREATE INDEX IF NOT EXISTS idx_edges_dst_name ON edges(dst_name);
             CREATE INDEX IF NOT EXISTS idx_edges_dst_file_id ON edges(dst_file_id);
             CREATE INDEX IF NOT EXISTS idx_edges_src_file_id ON edges(src_file_id);",
        )?;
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

    pub fn set_meta(&self, key: &str, value: &str) -> Result<()> {
        self.conn.execute(
            "INSERT INTO meta(key, value) VALUES (?1, ?2)
             ON CONFLICT(key) DO UPDATE SET value = excluded.value",
            params![key, value],
        )?;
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
        let tx = self.conn.transaction()?;

        tx.execute(
            "DELETE FROM symbols_fts WHERE file_path = ?1",
            params![path],
        )?;
        tx.execute("DELETE FROM files WHERE path = ?1", params![path])?;

        tx.execute(
            "INSERT INTO files(path, language, mtime_ns, size_bytes, line_count)
             VALUES (?1, ?2, ?3, ?4, ?5)",
            params![path, lang.as_str(), mtime_ns, size_bytes, line_count],
        )?;
        let file_id = tx.last_insert_rowid();

        let mut sym_ids: Vec<i64> = Vec::with_capacity(extracted.symbols.len());
        {
            let mut ins_sym = tx.prepare(
                "INSERT INTO symbols(file_id, parent_id, kind, name, qualified_name, signature, doc, start_line, end_line)
                 VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9)",
            )?;
            let mut ins_fts = tx.prepare(
                "INSERT INTO symbols_fts(symbol_id, name, qualified_name, signature, doc, file_path)
                 VALUES (?1, ?2, ?3, ?4, ?5, ?6)",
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
                "INSERT INTO edges(src_file_id, src_symbol_id, dst_symbol_id, dst_file_id, dst_name, kind, line, confidence)
                 VALUES (?1, ?2, NULL, NULL, ?3, ?4, ?5, 'unresolved')",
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
                ])?;
            }
        }

        tx.commit()?;
        Ok(())
    }

    pub fn remove_file(&mut self, path: &str) -> Result<()> {
        let tx = self.conn.transaction()?;
        tx.execute(
            "DELETE FROM symbols_fts WHERE file_path = ?1",
            params![path],
        )?;
        tx.execute("DELETE FROM files WHERE path = ?1", params![path])?;
        tx.commit()?;
        Ok(())
    }

    pub fn resolve_edges(&mut self) -> Result<()> {
        let mut file_by_path: HashMap<String, i64> = HashMap::new();
        let mut file_info_by_id: HashMap<i64, (String, String)> = HashMap::new();
        {
            let mut stmt = self.conn.prepare("SELECT id, path, language FROM files")?;
            let rows = stmt.query_map([], |row| {
                Ok((
                    row.get::<_, i64>(0)?,
                    row.get::<_, String>(1)?,
                    row.get::<_, String>(2)?,
                ))
            })?;
            for row in rows {
                let (id, path, lang) = row?;
                file_by_path.insert(path.clone(), id);
                file_info_by_id.insert(id, (path, lang));
            }
        }

        let mut all_paths: Vec<String> = file_by_path.keys().cloned().collect();
        all_paths.sort();

        let mut by_qualified: HashMap<String, Vec<SymLookupEntry>> = HashMap::new();
        let mut by_name: HashMap<String, Vec<SymLookupEntry>> = HashMap::new();
        {
            let mut stmt = self.conn.prepare(
                "SELECT s.id, s.file_id, f.path, f.language, s.name, s.qualified_name
                 FROM symbols s
                 JOIN files f ON f.id = s.file_id",
            )?;
            let rows = stmt.query_map([], |row| {
                Ok((
                    row.get::<_, i64>(0)?,
                    row.get::<_, i64>(1)?,
                    row.get::<_, String>(2)?,
                    row.get::<_, String>(3)?,
                    row.get::<_, String>(4)?,
                    row.get::<_, String>(5)?,
                ))
            })?;
            for row in rows {
                let (id, file_id, file_path, language, name, qualified_name) = row?;
                by_qualified
                    .entry(qualified_name)
                    .or_default()
                    .push(SymLookupEntry {
                        id,
                        file_id,
                        file_path: file_path.clone(),
                        language: language.clone(),
                    });
                by_name.entry(name).or_default().push(SymLookupEntry {
                    id,
                    file_id,
                    file_path,
                    language,
                });
            }
        }

        let mut updates: Vec<(i64, Option<i64>, Option<i64>, Confidence)> = Vec::new();
        {
            let mut stmt = self
                .conn
                .prepare("SELECT id, src_file_id, dst_name, kind FROM edges")?;
            let rows = stmt.query_map([], |row| {
                Ok((
                    row.get::<_, i64>(0)?,
                    row.get::<_, i64>(1)?,
                    row.get::<_, String>(2)?,
                    row.get::<_, String>(3)?,
                ))
            })?;

            for row in rows {
                let (edge_id, src_file_id, dst_name, kind_str) = row?;
                let kind = EdgeKind::from_str_db(&kind_str);
                let Some((src_path, src_lang)) = file_info_by_id.get(&src_file_id) else {
                    continue;
                };

                let resolved = match kind {
                    EdgeKind::IncludesFile => {
                        let normalized = resolve_relative_path(src_path, &dst_name);
                        if let Some(&fid) = file_by_path.get(&normalized) {
                            (None, Some(fid), Confidence::Exact)
                        } else {
                            let norm_dst = dst_name.replace('\\', "/");
                            let suffix = norm_dst.trim_start_matches("./");
                            let mut matches = all_paths
                                .iter()
                                .filter(|p| {
                                    p.as_str() == suffix
                                        || p.ends_with(&format!("/{suffix}"))
                                })
                                .collect::<Vec<_>>();
                            if matches.len() == 1 {
                                let fid = file_by_path[matches.remove(0)];
                                (None, Some(fid), Confidence::Exact)
                            } else {
                                (None, None, Confidence::Unresolved)
                            }
                        }
                    }
                    EdgeKind::Calls | EdgeKind::ReadsUniform => {
                        resolve_callable(
                            src_file_id,
                            src_path,
                            src_lang,
                            &dst_name,
                            &by_qualified,
                            &by_name,
                        )
                    }
                    EdgeKind::Imports | EdgeKind::UsesType => {
                        if let Some(cands) = by_qualified.get(&dst_name) {
                            if cands.len() == 1 {
                                (Some(cands[0].id), None, Confidence::Exact)
                            } else {
                                (None, None, Confidence::Unresolved)
                            }
                        } else {
                            (None, None, Confidence::Unresolved)
                        }
                    }
                };

                if resolved.2 != Confidence::Unresolved {
                    updates.push((edge_id, resolved.0, resolved.1, resolved.2));
                }
            }
        }

        let tx = self.conn.transaction()?;
        tx.execute(
            "UPDATE edges SET dst_symbol_id = NULL, dst_file_id = NULL, confidence = 'unresolved'",
            [],
        )?;
        {
            let mut upd = tx.prepare(
                "UPDATE edges SET dst_symbol_id = ?1, dst_file_id = ?2, confidence = ?3 WHERE id = ?4",
            )?;
            for (edge_id, dst_sym_id, dst_file_id, conf) in updates {
                upd.execute(params![dst_sym_id, dst_file_id, conf.as_str(), edge_id])?;
            }
        }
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
                    s.qualified_name, s.signature, s.doc, s.start_line, s.end_line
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
            &q_trimmed,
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
                    s.qualified_name, s.signature, s.doc, s.start_line, s.end_line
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
            let results = self.search_fts_raw(fts_q, lang, kind, limit)?;
            if !results.is_empty() {
                return Ok(results);
            }
        }
        self.search_like(query, lang, kind, limit)
    }

    fn search_fts_raw(
        &self,
        fts_query: &str,
        lang: Option<Language>,
        kind: Option<SymbolKind>,
        limit: usize,
    ) -> Result<Vec<SymbolRecord>> {
        let lang_str = lang.map(|l| l.as_str().to_string());
        let kind_str = kind.map(|k| k.as_str().to_string());

        let mut stmt = self.conn.prepare(
            "SELECT s.id, s.file_id, f.path, f.language, s.parent_id, s.kind, s.name,
                    s.qualified_name, s.signature, s.doc, s.start_line, s.end_line
             FROM symbols_fts
             JOIN symbols s ON s.id = CAST(symbols_fts.symbol_id AS INTEGER)
             JOIN files f ON f.id = s.file_id
             WHERE symbols_fts MATCH ?1
               AND (?2 IS NULL OR f.language = ?2)
               AND (?3 IS NULL OR s.kind = ?3)
             ORDER BY bm25(symbols_fts) ASC, s.name ASC
             LIMIT ?4",
        )?;
        let rows = stmt.query_map(
            params![fts_query, lang_str, kind_str, limit as i64],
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
                    s.qualified_name, s.signature, s.doc, s.start_line, s.end_line
             FROM symbols s
             JOIN files f ON f.id = s.file_id
             WHERE (s.qualified_name LIKE ?1 ESCAPE '\\' OR s.name LIKE ?1 ESCAPE '\\' OR s.signature LIKE ?1 ESCAPE '\\' OR s.doc LIKE ?1 ESCAPE '\\' OR f.path LIKE ?1 ESCAPE '\\')
               AND (?2 IS NULL OR f.language = ?2)
               AND (?3 IS NULL OR s.kind = ?3)
             ORDER BY CASE WHEN s.name = ?4 THEN 0 WHEN s.qualified_name = ?4 THEN 1 ELSE 2 END,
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
                        s.qualified_name, s.signature, s.doc, s.start_line, s.end_line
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
                        s.qualified_name, s.signature, s.doc, s.start_line, s.end_line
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
                    s.qualified_name, s.signature, s.doc, s.start_line, s.end_line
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
        let mut stmt = self.conn.prepare(
            "SELECT e.id, sf.path, e.src_symbol_id, ss.qualified_name,
                    e.dst_symbol_id, df.path, ds.qualified_name,
                    e.dst_name, e.kind, e.line, e.confidence
             FROM edges e
             JOIN files sf ON sf.id = e.src_file_id
             LEFT JOIN symbols ss ON ss.id = e.src_symbol_id
             LEFT JOIN files df ON df.id = e.dst_file_id
             LEFT JOIN symbols ds ON ds.id = e.dst_symbol_id
             WHERE e.dst_symbol_id = ?1
                OR (e.dst_name = ?2 AND sf.language = ?3 AND e.kind IN ('calls', 'reads_uniform')
                    AND (e.dst_symbol_id IS NULL OR e.confidence = 'ambiguous'))
             ORDER BY sf.path ASC, e.line ASC",
        )?;
        let rows = stmt.query_map(
            params![sym.id, sym.name, sym.language],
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

fn build_fts_query(query: &str) -> Option<String> {
    let tokens: Vec<String> = query
        .split(|c: char| !c.is_alphanumeric() && c != '_')
        .filter(|tok| !tok.is_empty())
        .map(|tok| format!("\"{tok}\"*"))
        .collect();
    if tokens.is_empty() {
        None
    } else {
        Some(tokens.join(" AND "))
    }
}

fn parent_dir(path: &str) -> &str {
    match path.rsplit_once('/') {
        Some((dir, _)) => dir,
        None => "",
    }
}

fn top_dir(path: &str) -> &str {
    match path.split_once('/') {
        Some((dir, _)) => dir,
        None => "",
    }
}

fn resolve_relative_path(src_file_path: &str, relative: &str) -> String {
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
    // 1. Exact match in by_qualified
    if let Some(cands) = by_qualified.get(dst_name) {
        if cands.len() == 1 {
            return (Some(cands[0].id()), None, Confidence::Exact);
        }
        let same_file: Vec<&T> = cands.iter().filter(|c| c.file_id() == src_file_id).collect();
        if let Some(first) = same_file.first() {
            return (Some(first.id()), None, Confidence::Exact);
        }
        let same_lang: Vec<&T> = cands.iter().filter(|c| c.language() == src_lang).collect();
        if let Some(first) = same_lang.first() {
            return (Some(first.id()), None, Confidence::Ambiguous);
        }
        return (Some(cands[0].id()), None, Confidence::Ambiguous);
    }

    // 2. Match in by_name
    let Some(cands) = by_name.get(dst_name) else {
        return (None, None, Confidence::Unresolved);
    };

    let same_file: Vec<&T> = cands.iter().filter(|c| c.file_id() == src_file_id).collect();
    if !same_file.is_empty() {
        let conf = if same_file.len() == 1 {
            Confidence::Local
        } else {
            Confidence::Ambiguous
        };
        return (Some(same_file[0].id()), None, conf);
    }

    let src_dir = parent_dir(src_path);
    if src_lang == "wgsl" {
        let wgsl_cands: Vec<&T> = cands.iter().filter(|c| c.language() == "wgsl").collect();
        if !wgsl_cands.is_empty() {
            if wgsl_cands.len() == 1 {
                return (Some(wgsl_cands[0].id()), None, Confidence::Local);
            }
            let same_dir: Vec<&&T> = wgsl_cands
                .iter()
                .filter(|c| parent_dir(c.file_path()) == src_dir)
                .collect();
            if same_dir.len() == 1 {
                return (Some(same_dir[0].id()), None, Confidence::Local);
            }
            return (Some(wgsl_cands[0].id()), None, Confidence::Ambiguous);
        }
    }

    let same_lang: Vec<&T> = cands.iter().filter(|c| c.language() == src_lang).collect();
    if !same_lang.is_empty() {
        if same_lang.len() == 1 {
            return (Some(same_lang[0].id()), None, Confidence::Exact);
        }
        let src_top = top_dir(src_path);
        let same_top: Vec<&&T> = same_lang
            .iter()
            .filter(|c| top_dir(c.file_path()) == src_top)
            .collect();
        if !same_top.is_empty() {
            let conf = if same_top.len() == 1 {
                Confidence::Exact
            } else {
                Confidence::Ambiguous
            };
            return (Some(same_top[0].id()), None, conf);
        }
        return (Some(same_lang[0].id()), None, Confidence::Ambiguous);
    }

    if cands.len() == 1 {
        (Some(cands[0].id()), None, Confidence::Exact)
    } else {
        (Some(cands[0].id()), None, Confidence::Ambiguous)
    }
}

trait HasSymInfo {
    fn id(&self) -> i64;
    fn file_id(&self) -> i64;
    fn file_path(&self) -> &str;
    fn language(&self) -> &str;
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
}

struct SymLookupEntry {
    id: i64,
    file_id: i64,
    file_path: String,
    language: String,
}

impl HasSymInfo for SymLookupEntry {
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
                },
            ],
            edges: vec![],
        };
        db.replace_file_data("src/lib.rs", Language::Rust, 100, 200, 12, &file)
            .unwrap();
        assert_eq!(db.totals().unwrap(), (1, 2, 0));

        // Replace with 1 symbol
        let file2 = ExtractedFile {
            symbols: vec![make_sym(SymbolKind::Function, "baz", "baz", 1, 3)],
            edges: vec![],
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
            }],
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
        };
        let wgsl_main = ExtractedFile {
            symbols: vec![make_sym(SymbolKind::ShaderStage, "fs_main", "fs_main", 1, 20)],
            edges: vec![
                ExtractedEdge {
                    src_symbol_index: Some(0),
                    dst_name: "painted_incidence".to_string(),
                    kind: EdgeKind::Calls,
                    line: 8,
                },
                ExtractedEdge {
                    src_symbol_index: Some(0),
                    dst_name: "wgsl_helper".to_string(),
                    kind: EdgeKind::Calls,
                    line: 9,
                },
            ],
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
                },
                ExtractedEdge {
                    src_symbol_index: Some(3),
                    dst_name: "update".to_string(),
                    kind: EdgeKind::Calls,
                    line: 15,
                },
            ],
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
        };
        let f2 = ExtractedFile {
            symbols: vec![make_sym(SymbolKind::Function, "axb", "axb", 1, 2)],
            edges: vec![],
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
}
