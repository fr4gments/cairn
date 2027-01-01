use std::collections::{HashMap, HashSet};
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail};
use serde_json::{Value, json};

use crate::db::{Database, default_db_path};
use crate::git::DiffScope;
use crate::mcp_config::clean_verbatim_prefix;
use crate::model::{HotspotSort, Language, SymbolKind};
use crate::query;
use crate::scanner;

/// Maximum number of simultaneously open SQLite connections cached in multi-repo mode.
const MAX_CACHED_DBS: usize = 8;
/// Maximum number of workspace roots retained from an MCP client's `roots/list` response.
const MAX_MCP_ROOTS: usize = 64;
/// Maximum length accepted for a `file://` URI or `repo` argument.
const MAX_REPO_ARG_LEN: usize = 4096;

pub fn run_mcp_server(repo_root: &Path, db: &mut Database, auto_refresh: bool) -> Result<()> {
    let mut server = McpServer::new_pinned(repo_root, db, auto_refresh);
    run_stdio_loop(&mut server)
}

pub fn run_mcp_server_multi_repo(auto_refresh: bool) -> Result<()> {
    let mut server = McpServer::new_multi_repo(auto_refresh);
    run_stdio_loop(&mut server)
}

fn run_stdio_loop(server: &mut McpServer<'_>) -> Result<()> {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = stdin.lock();
    let mut out = io::BufWriter::new(stdout.lock());
    let mut buf = Vec::new();

    loop {
        buf.clear();
        let n = match reader.read_until(b'\n', &mut buf) {
            Ok(n) => n,
            Err(err) => {
                eprintln!("cairn mcp: stdin read error: {err}");
                break;
            }
        };
        if n == 0 {
            break;
        }
        let responses = server.handle_bytes(&buf);
        if !responses.is_empty() {
            for resp in responses {
                writeln!(out, "{resp}")?;
            }
            out.flush()?;
        }
    }
    Ok(())
}

/// Single-shot JSON-RPC handler pinned to one `(repo_root, db)`.
pub fn handle_json_rpc_bytes(
    raw: &[u8],
    repo_root: &Path,
    db: &mut Database,
    auto_refresh: bool,
) -> Option<String> {
    let mut server = McpServer::new_pinned(repo_root, db, auto_refresh);
    server.handle_bytes(raw).into_iter().next()
}

/// Single-shot JSON-RPC line handler pinned to one `(repo_root, db)`.
pub fn handle_json_rpc_line(
    line: &str,
    repo_root: &Path,
    db: &mut Database,
    auto_refresh: bool,
) -> Option<String> {
    let mut server = McpServer::new_pinned(repo_root, db, auto_refresh);
    server.handle_line(line).into_iter().next()
}

struct DbPool {
    entries: HashMap<PathBuf, (u64, Database)>,
    tick: u64,
    #[cfg(test)]
    cache_dir_override: Option<PathBuf>,
}

impl DbPool {
    fn new() -> Self {
        Self {
            entries: HashMap::new(),
            tick: 0,
            #[cfg(test)]
            cache_dir_override: None,
        }
    }

    fn db_path_for(&self, canonical_repo: &Path) -> Result<PathBuf> {
        #[cfg(test)]
        if let Some(dir) = &self.cache_dir_override {
            let mut h1: u64 = 0xcbf29ce484222325;
            let mut h2: u64 = 0x84222325cbf29ce4;
            for b in canonical_repo.as_os_str().as_encoded_bytes() {
                h1 ^= u64::from(*b);
                h1 = h1.wrapping_mul(0x100000001b3);
                h2 = h2.wrapping_mul(0x100000001b3);
                h2 ^= u64::from(*b);
            }
            return Ok(dir.join(format!("{h1:016x}{h2:016x}.db")));
        }
        default_db_path(canonical_repo)
    }

    fn get_or_open(&mut self, canonical_repo: &Path) -> Result<&mut Database> {
        self.tick = self.tick.wrapping_add(1);
        let now = self.tick;
        if let Some((last_used, _)) = self.entries.get_mut(canonical_repo) {
            *last_used = now;
            return Ok(&mut self.entries.get_mut(canonical_repo).unwrap().1);
        }

        let db_path = self.db_path_for(canonical_repo)?;
        let db = Database::open(&db_path)?;

        if self.entries.len() >= MAX_CACHED_DBS
            && let Some(oldest_key) = self
                .entries
                .iter()
                .min_by_key(|(_, (t, _))| *t)
                .map(|(k, _)| k.clone())
        {
            self.entries.remove(&oldest_key);
        }

        let key = canonical_repo.to_path_buf();
        self.entries.insert(key.clone(), (now, db));
        Ok(&mut self.entries.get_mut(&key).unwrap().1)
    }
}

enum ServerMode<'a> {
    Pinned {
        repo_root: PathBuf,
        db: &'a mut Database,
    },
    MultiRepo {
        pool: DbPool,
        roots: Vec<PathBuf>,
        /// True when the client announced >= 1 workspace folder (`roots/list` or `initialize`),
        /// all of which were refused or invalid (prevents silently falling back to an
        /// unrelated `cwd`).
        reported_roots_all_invalid: bool,
        client_supports_roots: bool,
        next_roots_seq: u64,
        applied_roots_seq: u64,
        #[cfg(test)]
        cwd_override: Option<PathBuf>,
    },
}

pub struct McpServer<'a> {
    mode: ServerMode<'a>,
    auto_refresh: bool,
}

impl<'a> McpServer<'a> {
    pub fn new_pinned(repo_root: &Path, db: &'a mut Database, auto_refresh: bool) -> Self {
        let canonical = repo_root
            .canonicalize()
            .unwrap_or_else(|_| repo_root.to_path_buf());
        Self {
            mode: ServerMode::Pinned {
                repo_root: canonical,
                db,
            },
            auto_refresh,
        }
    }

    pub fn new_multi_repo(auto_refresh: bool) -> Self {
        Self {
            mode: ServerMode::MultiRepo {
                pool: DbPool::new(),
                roots: Vec::new(),
                reported_roots_all_invalid: false,
                client_supports_roots: false,
                next_roots_seq: 0,
                applied_roots_seq: 0,
                #[cfg(test)]
                cwd_override: None,
            },
            auto_refresh,
        }
    }

    pub fn handle_bytes(&mut self, raw: &[u8]) -> Vec<String> {
        let line = match std::str::from_utf8(raw) {
            Ok(s) => s,
            Err(err) => {
                return vec![
                    json!({
                        "jsonrpc": "2.0",
                        "id": Value::Null,
                        "error": { "code": -32700, "message": format!("invalid UTF-8: {err}") }
                    })
                    .to_string(),
                ];
            }
        };
        if line.trim().is_empty() {
            return Vec::new();
        }
        self.handle_line(line)
    }

    pub fn handle_line(&mut self, line: &str) -> Vec<String> {
        let req: Value = match serde_json::from_str(line) {
            Ok(v) => v,
            Err(err) => {
                return vec![
                    json!({
                        "jsonrpc": "2.0",
                        "id": Value::Null,
                        "error": { "code": -32700, "message": format!("parse error: {err}") }
                    })
                    .to_string(),
                ];
            }
        };

        if !req.is_object() {
            return vec![
                json!({
                    "jsonrpc": "2.0",
                    "id": Value::Null,
                    "error": { "code": -32600, "message": "invalid request: expected JSON object" }
                })
                .to_string(),
            ];
        }

        // JSON-RPC 2.0 response from client (e.g. reply to our server-initiated `roots/list`).
        if req.get("method").is_none()
            && (req.get("result").is_some() || req.get("error").is_some())
        {
            self.handle_client_response(&req);
            return Vec::new();
        }

        // Per JSON-RPC 2.0, messages without an `id` field are notifications
        // and MUST NOT receive a response (though they may trigger server requests).
        let Some(id) = req.get("id").cloned() else {
            if let Some(method) = req.get("method").and_then(|v| v.as_str()) {
                return self.handle_notification(method);
            }
            return Vec::new();
        };

        let Some(method) = req.get("method").and_then(|v| v.as_str()) else {
            return vec![
                json!({
                    "jsonrpc": "2.0",
                    "id": id,
                    "error": { "code": -32600, "message": "invalid request: missing string 'method'" }
                })
                .to_string(),
            ];
        };
        if method.starts_with("notifications/") {
            return Vec::new();
        }

        let result = match method {
            "initialize" => {
                let params = req.get("params").unwrap_or(&Value::Null);
                self.handle_initialize(params);
                Ok(json!({
                    "protocolVersion": "2024-11-05",
                    "capabilities": { "tools": {} },
                    "serverInfo": {
                        "name": "cairn",
                        "version": env!("CARGO_PKG_VERSION")
                    }
                }))
            }
            "ping" => Ok(json!({})),
            "tools/list" => Ok(json!({ "tools": tool_definitions() })),
            "tools/call" => {
                let params = req.get("params").cloned().unwrap_or(Value::Null);
                let name = params.get("name").and_then(|v| v.as_str()).unwrap_or("");
                let raw_args = params.get("arguments").cloned().unwrap_or(Value::Null);

                if !is_known_tool(name) {
                    Err((-32602, format!("unknown tool: {name}")))
                } else {
                    let args_res = match raw_args {
                        Value::Null => Ok(json!({})),
                        Value::Object(_) => Ok(raw_args),
                        _ => Err(anyhow::anyhow!("'arguments' must be a JSON object")),
                    };
                    match args_res.and_then(|args| self.call_tool(name, &args)) {
                        Ok(text) => Ok(json!({
                            "content": [{ "type": "text", "text": text }]
                        })),
                        Err(err) => Ok(json!({
                            "content": [{ "type": "text", "text": err.to_string() }],
                            "isError": true
                        })),
                    }
                }
            }
            other => Err((-32601, format!("method not found: {other}"))),
        };

        let response = match result {
            Ok(val) => json!({
                "jsonrpc": "2.0",
                "id": id,
                "result": val
            }),
            Err((code, message)) => json!({
                "jsonrpc": "2.0",
                "id": id,
                "error": { "code": code, "message": message }
            }),
        };
        vec![response.to_string()]
    }

    fn handle_initialize(&mut self, params: &Value) {
        let ServerMode::MultiRepo {
            roots,
            reported_roots_all_invalid,
            client_supports_roots,
            ..
        } = &mut self.mode
        else {
            return;
        };

        if let Some(caps) = params.get("capabilities").and_then(|v| v.as_object())
            && caps.get("roots").is_some_and(|v| !v.is_null())
        {
            *client_supports_roots = true;
        }

        // Opportunistic fallback for clients passing `workspaceFolders` or `rootUri` in
        // `initialize.params` without supporting `roots/list`.
        if roots.is_empty() {
            let mut uris: Vec<&str> = Vec::new();
            if let Some(folders) = params.get("workspaceFolders").and_then(|v| v.as_array()) {
                for f in folders.iter().take(MAX_MCP_ROOTS) {
                    if let Some(uri) = f.get("uri").and_then(|v| v.as_str()) {
                        uris.push(uri);
                    }
                }
            }
            if uris.is_empty()
                && let Some(uri) = params.get("rootUri").and_then(|v| v.as_str())
            {
                uris.push(uri);
            }
            uris.retain(|uri| !uri.is_empty());
            if !uris.is_empty() {
                *roots = validate_root_uris(&uris);
                *reported_roots_all_invalid = roots.is_empty();
            }
        }
    }

    fn handle_notification(&mut self, method: &str) -> Vec<String> {
        let ServerMode::MultiRepo {
            client_supports_roots,
            next_roots_seq,
            ..
        } = &mut self.mode
        else {
            return Vec::new();
        };

        let should_request = match method {
            "notifications/initialized" => *client_supports_roots,
            "notifications/roots/list_changed" => true,
            _ => false,
        };
        if !should_request {
            return Vec::new();
        }

        *next_roots_seq = next_roots_seq.saturating_add(1);
        let req_id = format!("cairn-roots-{}", *next_roots_seq);
        vec![
            json!({
                "jsonrpc": "2.0",
                "id": req_id,
                "method": "roots/list",
                "params": {}
            })
            .to_string(),
        ]
    }

    fn handle_client_response(&mut self, resp: &Value) {
        let ServerMode::MultiRepo {
            roots,
            reported_roots_all_invalid,
            next_roots_seq,
            applied_roots_seq,
            ..
        } = &mut self.mode
        else {
            return;
        };

        let Some(id_str) = resp.get("id").and_then(|v| v.as_str()) else {
            return;
        };
        let Some(seq_str) = id_str.strip_prefix("cairn-roots-") else {
            return;
        };
        let Ok(seq) = seq_str.parse::<u64>() else {
            return;
        };
        if seq <= *applied_roots_seq || seq > *next_roots_seq {
            return;
        }
        *applied_roots_seq = seq;

        // Preserve any previously known roots if the client returned an error.
        if resp.get("error").is_some() {
            return;
        }

        if let Some(arr) = resp
            .get("result")
            .and_then(|r| r.get("roots"))
            .and_then(|v| v.as_array())
        {
            let uris: Vec<&str> = arr
                .iter()
                .take(MAX_MCP_ROOTS)
                .filter_map(|item| item.get("uri").and_then(|v| v.as_str()))
                .collect();
            let valid = validate_root_uris(&uris);
            *reported_roots_all_invalid = !arr.is_empty() && valid.is_empty();
            *roots = valid;
        }
    }

    fn call_tool(&mut self, name: &str, args: &Value) -> Result<String> {
        let explicit_repo = parse_optional_repo_arg(args)?;
        let auto_refresh = self.auto_refresh;

        match &mut self.mode {
            ServerMode::Pinned { repo_root, db } => {
                if let Some(req_repo) = explicit_repo {
                    let canon = validate_existing_dir(req_repo)?;
                    if canon != *repo_root {
                        bail!(
                            "this cairn mcp server is pinned to '{}'; start 'cairn mcp' without --repo for multi-repo mode",
                            format_repo_display(repo_root)
                        );
                    }
                }
                if auto_refresh {
                    scanner::scan_repo(repo_root, db, false)?;
                } else {
                    db.check_schema()?;
                }
                dispatch_tool(name, args, repo_root, db)
            }
            ServerMode::MultiRepo {
                pool,
                roots,
                reported_roots_all_invalid,
                client_supports_roots,
                next_roots_seq,
                applied_roots_seq,
                #[cfg(test)]
                cwd_override,
            } => {
                // The client has a workspace to report (or a new one), but we do not know it yet.
                let roots_pending = *next_roots_seq > *applied_roots_seq
                    || (*client_supports_roots && *next_roots_seq == 0);
                let target_repo = if let Some(req_repo) = explicit_repo {
                    let canon = validate_existing_dir(req_repo)?;
                    if is_refused_repo_root(&canon) {
                        bail!(
                            "refusing to index broad/system directory '{}'; pass a specific project repository path",
                            format_repo_display(&canon)
                        );
                    }
                    canon
                } else if roots_pending {
                    bail!(
                        "the MCP client has not reported its workspace folder yet; call the tool again, or pass the 'repo' argument with an absolute path to your project"
                    );
                } else if let Some(root) = roots.first() {
                    // Never move on to another folder by ourselves: the answer would be about
                    // a project that the caller did not ask for.
                    match live_root(root) {
                        Some(canon) => canon,
                        None => bail!(
                            "workspace folder '{}' reported by the MCP client is no longer available; pass the 'repo' argument with an absolute path to your project",
                            format_repo_display(root)
                        ),
                    }
                } else if *reported_roots_all_invalid {
                    bail!(
                        "workspace root(s) reported by the MCP client are not valid project repositories (broad/system or missing directories are refused); pass the 'repo' argument with an absolute path to your project"
                    );
                } else {
                    #[cfg(test)]
                    let cwd_opt = match cwd_override {
                        Some(p) => Some(p.clone()),
                        None => std::env::current_dir().ok(),
                    };
                    #[cfg(not(test))]
                    let cwd_opt = std::env::current_dir().ok();

                    match cwd_opt
                        .and_then(|p| p.canonicalize().ok())
                        .filter(|p| !is_refused_repo_root(p) && has_project_marker(p))
                    {
                        Some(cwd) => cwd,
                        None => bail!(
                            "no repository selected (no workspace root reported by the MCP client and current working directory has no '.git' or project file such as 'Cargo.toml'); pass the 'repo' argument with an absolute path to your project"
                        ),
                    }
                };

                let db = pool.get_or_open(&target_repo)?;
                if auto_refresh {
                    scanner::scan_repo(&target_repo, db, false)?;
                } else {
                    db.check_schema()?;
                }
                dispatch_tool(name, args, &target_repo, db)
            }
        }
    }
}

fn parse_optional_repo_arg(args: &Value) -> Result<Option<&str>> {
    match args.get("repo") {
        None | Some(Value::Null) => Ok(None),
        Some(Value::String(s)) => {
            if s.is_empty() {
                return Ok(None);
            }
            if s.len() > MAX_REPO_ARG_LEN {
                bail!("'repo' exceeds maximum length of {MAX_REPO_ARG_LEN} bytes");
            }
            if s.chars().any(query::is_unsafe_char) {
                bail!("'repo' must not contain control or bidi format characters");
            }
            if !Path::new(s).is_absolute() {
                bail!("'repo' must be an absolute path");
            }
            Ok(Some(s.as_str()))
        }
        Some(_) => bail!("'repo' must be a string"),
    }
}

fn validate_existing_dir(raw: &str) -> Result<PathBuf> {
    let p = Path::new(raw);
    if !p.is_dir() {
        bail!(
            "repository path does not exist or is not a directory: {}",
            query::sanitize_inline(raw)
        );
    }
    p.canonicalize().with_context(|| {
        format!(
            "failed to canonicalize repository path: {}",
            query::sanitize_inline(raw)
        )
    })
}

/// Checks again, at call time, a root that was valid when the client reported it.
fn live_root(root: &Path) -> Option<PathBuf> {
    root.canonicalize()
        .ok()
        .filter(|canon| canon.is_dir() && !is_refused_repo_root(canon))
}

/// Tells whether a directory looks like the root of a project. Asked only of the working
/// directory, which nobody chose: it may be any folder the MCP client was started from.
fn has_project_marker(dir: &Path) -> bool {
    const MARKERS: &[&str] = &[
        ".git",
        ".hg",
        ".jj",
        "Cargo.toml",
        "package.json",
        "tsconfig.json",
        "jsconfig.json",
        "pyproject.toml",
        "setup.py",
        "setup.cfg",
        "requirements.txt",
        "build.zig",
        "CMakeLists.txt",
        "meson.build",
        "Makefile",
    ];
    MARKERS.iter().any(|name| dir.join(name).exists())
}

fn validate_root_uris(uris: &[&str]) -> Vec<PathBuf> {
    let mut seen: HashSet<PathBuf> = HashSet::new();
    let mut out = Vec::new();
    for &uri in uris {
        if let Some(path) = parse_file_uri(uri)
            && path.is_dir()
            && let Ok(canon) = path.canonicalize()
            && !is_refused_repo_root(&canon)
            && seen.insert(canon.clone())
        {
            out.push(canon);
        }
    }
    out
}

/// Decodes a local `file://` URI into a filesystem `PathBuf`.
/// Rejects remote hosts, non-`file://` schemes, invalid percent-escapes, NUL bytes,
/// control/bidi characters, and invalid UTF-8.
fn parse_file_uri(uri: &str) -> Option<PathBuf> {
    if uri.len() > MAX_REPO_ARG_LEN {
        return None;
    }
    let rest = uri.strip_prefix("file://")?;
    // Strip optional RFC 8089 query/fragment.
    let no_frag = rest.split('#').next().unwrap_or(rest);
    let no_query = no_frag.split('?').next().unwrap_or(no_frag);

    let encoded_path = if let Some(p) = no_query.strip_prefix('/') {
        // `file:///...` (empty authority)
        format!("/{p}")
    } else if let Some(after_host) = no_query.strip_prefix("localhost/") {
        format!("/{after_host}")
    } else if no_query.eq_ignore_ascii_case("localhost") {
        "/".to_string()
    } else {
        // Non-empty non-localhost authority (remote host / UNC) -> reject.
        return None;
    };

    let decoded = percent_decode_utf8(&encoded_path)?;
    if decoded.is_empty() || decoded.chars().any(query::is_unsafe_char) {
        return None;
    }

    #[cfg(windows)]
    let final_path = {
        let b = decoded.as_bytes();
        if b.len() >= 3 && b[0] == b'/' && b[1].is_ascii_alphabetic() && b[2] == b':' {
            decoded[1..].replace('/', "\\")
        } else {
            return None;
        }
    };
    #[cfg(not(windows))]
    let final_path = decoded;

    let path = PathBuf::from(final_path);
    if path.is_absolute() {
        Some(path)
    } else {
        None
    }
}

fn percent_decode_utf8(input: &str) -> Option<String> {
    let bytes = input.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'%' {
            if i + 2 >= bytes.len() {
                return None;
            }
            let hi = hex_val(bytes[i + 1])?;
            let lo = hex_val(bytes[i + 2])?;
            let val = (hi << 4) | lo;
            if val == 0 {
                return None;
            }
            out.push(val);
            i += 3;
        } else {
            if bytes[i] == 0 {
                return None;
            }
            out.push(bytes[i]);
            i += 1;
        }
    }
    String::from_utf8(out).ok()
}

fn hex_val(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

/// Refuses indexing filesystem roots, user home directories, temp roots, and OS system
/// directories in multi-repo mode so a global MCP server launched in `$HOME` or `/`
/// never crawls the machine.
fn is_refused_repo_root(canonical_path: &Path) -> bool {
    if canonical_path.parent().is_none() {
        return true;
    }

    for var in ["HOME", "USERPROFILE"] {
        if let Some(val) = std::env::var_os(var)
            && !val.is_empty()
            && let Ok(home) = Path::new(&val).canonicalize()
            && canonical_path == home
        {
            return true;
        }
    }

    if let Ok(tmp) = std::env::temp_dir().canonicalize()
        && canonical_path == tmp
    {
        return true;
    }

    #[cfg(unix)]
    {
        // Broad top-level containers: refuse the directory itself, but allow project
        // subdirectories beneath them (e.g. `/home/user/proj`, `/root/proj`, `/tmp/test-repo`).
        const EXACT_REFUSED: &[&str] = &[
            "/usr",
            "/var",
            "/bin",
            "/sbin",
            "/lib",
            "/lib64",
            "/opt",
            "/run",
            "/root",
            "/home",
            "/Users",
            "/Volumes",
            "/mnt",
            "/media",
            "/System",
            "/Library",
            "/Applications",
            "/private",
            "/private/var",
            "/tmp",
            "/private/tmp",
        ];
        for raw in EXACT_REFUSED {
            let p = Path::new(raw);
            if canonical_path == p {
                return true;
            }
            if let Ok(c) = p.canonicalize()
                && canonical_path == c
            {
                return true;
            }
        }

        // Virtual/system configuration trees: never valid code repositories even in subdirs.
        const SUBTREE_REFUSED: &[&str] = &["/etc", "/proc", "/sys", "/dev", "/boot"];
        for raw in SUBTREE_REFUSED {
            let p = Path::new(raw);
            if canonical_path == p || canonical_path.starts_with(p) {
                return true;
            }
            if let Ok(c) = p.canonicalize()
                && (canonical_path == c || canonical_path.starts_with(&c))
            {
                return true;
            }
        }
    }

    #[cfg(windows)]
    {
        for var in [
            "WINDIR",
            "SystemRoot",
            "ProgramFiles",
            "ProgramFiles(x86)",
            "ProgramData",
        ] {
            if let Some(val) = std::env::var_os(var)
                && !val.is_empty()
                && let Ok(sys) = Path::new(&val).canonicalize()
                && (canonical_path == sys || canonical_path.starts_with(&sys))
            {
                return true;
            }
        }
    }

    false
}

fn format_repo_display(path: &Path) -> String {
    let raw = clean_verbatim_prefix(&path.to_string_lossy());
    query::sanitize_inline(&raw)
}

fn is_known_tool(name: &str) -> bool {
    matches!(
        name,
        "cairn_map"
            | "cairn_outline"
            | "cairn_find"
            | "cairn_show"
            | "cairn_callers"
            | "cairn_callees"
            | "cairn_impact"
            | "cairn_diff_impact"
            | "cairn_hotspots"
            | "cairn_explore"
            | "cairn_dead"
            | "cairn_trace"
    )
}

fn dispatch_tool(name: &str, args: &Value, repo_root: &Path, db: &Database) -> Result<String> {
    match name {
        "cairn_map" => {
            let limit = args
                .get("limit")
                .and_then(|v| v.as_u64())
                .unwrap_or(20)
                .clamp(1, 500) as usize;
            let body = query::cmd_map(db, limit)?;
            Ok(format!("Repository: {}\n{body}", format_repo_display(repo_root)))
        }
        "cairn_outline" => {
            let file = req_str(args, "file")?;
            query::cmd_outline(db, file)
        }
        "cairn_find" => {
            let q = req_str(args, "query")?;
            let lang = match args.get("lang").and_then(|v| v.as_str()) {
                Some(s) => Some(Language::from_str_loose(s).ok_or_else(|| {
                    anyhow::anyhow!("unknown language '{s}' (expected rust, wgsl, glsl, python, cpp, js, ts, or zig)")
                })?),
                None => None,
            };
            let kind = match args.get("kind").and_then(|v| v.as_str()) {
                Some(s) => Some(SymbolKind::from_str_loose(s).ok_or_else(|| {
                    anyhow::anyhow!(
                        "unknown kind '{s}' (expected fn, method, shader, struct, class, interface, enum, trait, impl, type, const, static, binding, mod, or macro)"
                    )
                })?),
                None => None,
            };
            let limit = args
                .get("limit")
                .and_then(|v| v.as_u64())
                .unwrap_or(25)
                .clamp(1, 500) as usize;
            query::cmd_find(db, q, lang, kind, limit)
        }
        "cairn_show" => {
            let target = req_str(args, "target")?;
            let context = args.get("context").and_then(|v| v.as_u64()).unwrap_or(0).min(50) as u32;
            query::cmd_show(db, repo_root, target, context)
        }
        "cairn_callers" => {
            let target = req_str(args, "target")?;
            let depth = args.get("depth").and_then(|v| v.as_u64()).unwrap_or(1) as usize;
            let limit = args
                .get("limit")
                .and_then(|v| v.as_u64())
                .unwrap_or(40)
                .clamp(1, 500) as usize;
            query::cmd_callers(db, target, depth, limit)
        }
        "cairn_callees" => {
            let target = req_str(args, "target")?;
            let depth = args.get("depth").and_then(|v| v.as_u64()).unwrap_or(1) as usize;
            let limit = args
                .get("limit")
                .and_then(|v| v.as_u64())
                .unwrap_or(40)
                .clamp(1, 500) as usize;
            query::cmd_callees(db, target, depth, limit)
        }
        "cairn_impact" => {
            let target = req_str(args, "target")?;
            let depth = args.get("depth").and_then(|v| v.as_u64()).unwrap_or(3) as usize;
            let limit = args
                .get("limit")
                .and_then(|v| v.as_u64())
                .unwrap_or(60)
                .clamp(1, 500) as usize;
            query::cmd_impact(db, target, depth, limit)
        }
        "cairn_diff_impact" => {
            // A mistyped scope must not silently fall back to another diff.
            let base = match args.get("base") {
                None | Some(Value::Null) => None,
                Some(Value::String(s)) => Some(s.as_str()),
                Some(_) => anyhow::bail!("'base' must be a string"),
            };
            let staged = match args.get("staged") {
                None | Some(Value::Null) => false,
                Some(Value::Bool(b)) => *b,
                Some(_) => anyhow::bail!("'staged' must be a boolean"),
            };
            if base.is_some() && staged {
                anyhow::bail!("cannot combine 'base' and 'staged'");
            }
            let scope = if staged {
                DiffScope::Staged
            } else if let Some(b) = base {
                DiffScope::Base(b.to_string())
            } else {
                DiffScope::WorkingTree
            };
            let depth = args.get("depth").and_then(|v| v.as_u64()).unwrap_or(3) as usize;
            let limit = args
                .get("limit")
                .and_then(|v| v.as_u64())
                .unwrap_or(60)
                .clamp(1, 500) as usize;
            query::cmd_diff_impact(db, repo_root, &scope, depth, limit)
        }
        "cairn_hotspots" => {
            let lang = match args.get("lang").and_then(|v| v.as_str()) {
                Some(s) => Some(Language::from_str_loose(s).ok_or_else(|| {
                    anyhow::anyhow!("unknown language '{s}' (expected rust, wgsl, glsl, python, cpp, js, ts, or zig)")
                })?),
                None => None,
            };
            let by_str = args.get("by").and_then(|v| v.as_str()).unwrap_or("score");
            let sort_by = HotspotSort::from_str_loose(by_str).ok_or_else(|| {
                anyhow::anyhow!(
                    "unknown sort key '{by_str}' (expected score, fan-in, fan-out, or size)"
                )
            })?;
            let limit = args
                .get("limit")
                .and_then(|v| v.as_u64())
                .unwrap_or(15)
                .clamp(1, 200) as usize;
            query::cmd_hotspots(db, lang, sort_by, limit)
        }
        "cairn_explore" => {
            let q = req_str(args, "query")?;
            let lang = match args.get("lang").and_then(|v| v.as_str()) {
                Some(s) => Some(Language::from_str_loose(s).ok_or_else(|| {
                    anyhow::anyhow!("unknown language '{s}' (expected rust, wgsl, glsl, python, cpp, js, ts, or zig)")
                })?),
                None => None,
            };
            let max_symbols = args
                .get("max_symbols")
                .and_then(|v| v.as_u64())
                .unwrap_or(3)
                .clamp(1, 8) as usize;
            let max_lines = args
                .get("max_lines")
                .and_then(|v| v.as_u64())
                .unwrap_or(140)
                .clamp(20, 500) as usize;
            query::cmd_explore(db, repo_root, q, lang, max_symbols, max_lines)
        }
        "cairn_dead" => {
            let from = match args.get("from") {
                None | Some(Value::Null) => Vec::new(),
                Some(Value::String(s)) => {
                    if s.trim().is_empty() {
                        Vec::new()
                    } else {
                        vec![s.clone()]
                    }
                }
                Some(Value::Array(arr)) => {
                    let mut entries = Vec::with_capacity(arr.len());
                    for item in arr {
                        let s = item
                            .as_str()
                            .ok_or_else(|| anyhow::anyhow!("each 'from' entry must be a string"))?;
                        if !s.trim().is_empty() {
                            entries.push(s.to_string());
                        }
                    }
                    entries
                }
                Some(_) => anyhow::bail!("'from' must be a string or array of strings"),
            };
            let lang = match args.get("lang") {
                None | Some(Value::Null) => None,
                Some(Value::String(s)) => Some(Language::from_str_loose(s).ok_or_else(|| {
                    anyhow::anyhow!("unknown language '{s}' (expected rust, wgsl, glsl, python, cpp, js, ts, or zig)")
                })?),
                Some(_) => anyhow::bail!("'lang' must be a string"),
            };
            let include_exported = match args.get("include_exported") {
                None | Some(Value::Null) => false,
                Some(Value::Bool(b)) => *b,
                Some(_) => anyhow::bail!("'include_exported' must be a boolean"),
            };
            let limit = args
                .get("limit")
                .and_then(|v| v.as_u64())
                .unwrap_or(40)
                .clamp(1, 500) as usize;
            query::cmd_dead(db, repo_root, &from, lang, include_exported, limit)
        }
        "cairn_trace" => {
            let from = req_str(args, "from")?;
            let to = req_str(args, "to")?;
            let max_depth = match args.get("max_depth") {
                None | Some(Value::Null) => 8,
                Some(v) => v
                    .as_u64()
                    .ok_or_else(|| anyhow::anyhow!("'max_depth' must be a non-negative integer"))?
                    .clamp(1, 15) as usize,
            };
            let max_paths = match args.get("max_paths") {
                None | Some(Value::Null) => 3,
                Some(v) => v
                    .as_u64()
                    .ok_or_else(|| anyhow::anyhow!("'max_paths' must be a non-negative integer"))?
                    .clamp(1, 10) as usize,
            };
            let snippets = match args.get("snippets") {
                None | Some(Value::Null) => false,
                Some(Value::Bool(b)) => *b,
                Some(_) => anyhow::bail!("'snippets' must be a boolean"),
            };
            let exact = match args.get("exact") {
                None | Some(Value::Null) => false,
                Some(Value::Bool(b)) => *b,
                Some(_) => anyhow::bail!("'exact' must be a boolean"),
            };
            query::cmd_trace(
                db,
                repo_root,
                from,
                to,
                crate::trace::TraceOptions {
                    max_depth,
                    max_paths,
                    snippets,
                    exact_only: exact,
                },
            )
        }
        other => anyhow::bail!("unknown tool: {other}"),
    }
}

fn req_str<'a>(args: &'a Value, field: &str) -> Result<&'a str> {
    args.get(field)
        .and_then(|v| v.as_str())
        .ok_or_else(|| anyhow::anyhow!("missing required string argument '{field}'"))
}

fn repo_prop() -> Value {
    json!({
        "type": "string",
        "description": "Optional absolute path to the repository root (multi-repo mode; defaults to the active MCP workspace root or server --repo)."
    })
}

fn tool_definitions() -> Value {
    let repo = repo_prop();
    json!([
        {
            "name": "cairn_map",
            "description": "Compact repository overview: active repo path, indexed counts, languages, top directories, and entry points.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "repo": repo,
                    "limit": { "type": "integer", "description": "Max directories and entry points (default 20)." }
                }
            }
        },
        {
            "name": "cairn_outline",
            "description": "List symbols in a file with IDs, line ranges, kinds, and signatures.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "repo": repo,
                    "file": { "type": "string", "description": "File path or suffix to match." }
                },
                "required": ["file"]
            }
        },
        {
            "name": "cairn_find",
            "description": "Search symbols by name, qualified name, signature, doc, or file path.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "repo": repo,
                    "query": { "type": "string", "description": "Search query." },
                    "lang": { "type": "string", "description": "Optional language filter (rust, wgsl, glsl, python, cpp, javascript, typescript, zig)." },
                    "kind": { "type": "string", "description": "Optional symbol kind filter (fn, method, struct, shader, ...)." },
                    "limit": { "type": "integer", "description": "Max results (default 25)." }
                },
                "required": ["query"]
            }
        },
        {
            "name": "cairn_show",
            "description": "Show the exact source lines of a symbol from disk.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "repo": repo,
                    "target": { "type": "string", "description": "Symbol #id, qualified name, name, or file:name." },
                    "context": { "type": "integer", "description": "Extra context lines before and after (default 0)." }
                },
                "required": ["target"]
            }
        },
        {
            "name": "cairn_callers",
            "description": "Find incoming callers (and Rust include_str!, Zig @embedFile, or C++/GLSL #include links for shader files) of a symbol.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "repo": repo,
                    "target": { "type": "string", "description": "Symbol id, qualified name, name, or file:name." },
                    "depth": { "type": "integer", "description": "BFS depth 1..=4 (default 1)." },
                    "limit": { "type": "integer", "description": "Max edges to emit (default 40)." }
                },
                "required": ["target"]
            }
        },
        {
            "name": "cairn_callees",
            "description": "Find outgoing calls/references from a symbol.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "repo": repo,
                    "target": { "type": "string", "description": "Symbol id, qualified name, name, or file:name." },
                    "depth": { "type": "integer", "description": "BFS depth 1..=4 (default 1)." },
                    "limit": { "type": "integer", "description": "Max edges to emit (default 40)." }
                },
                "required": ["target"]
            }
        },
        {
            "name": "cairn_impact",
            "description": "Compute transitive blast radius of changing a symbol, grouped by file.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "repo": repo,
                    "target": { "type": "string", "description": "Symbol id, qualified name, name, or file:name." },
                    "depth": { "type": "integer", "description": "BFS depth 1..=4 (default 3)." },
                    "limit": { "type": "integer", "description": "Max callers to inspect (default 60)." }
                },
                "required": ["target"]
            }
        },
        {
            "name": "cairn_diff_impact",
            "description": "Map changed lines from git diff to modified symbols and compute their aggregated transitive blast radius.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "repo": repo,
                    "base": { "type": "string", "description": "Optional base git ref to diff against (cannot be combined with staged)." },
                    "staged": { "type": "boolean", "description": "If true, diff only staged changes (cannot be combined with base)." },
                    "depth": { "type": "integer", "description": "BFS depth 1..=4 (default 3)." },
                    "limit": { "type": "integer", "description": "Max callers/items to emit (default 60, max 500)." }
                }
            }
        },
        {
            "name": "cairn_hotspots",
            "description": "Rank callable symbols by coupling and size (fan-in, fan-out, line count) plus largest files.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "repo": repo,
                    "lang": { "type": "string", "description": "Optional language filter (rust, wgsl, glsl, python, cpp, javascript, typescript, zig)." },
                    "by": { "type": "string", "description": "Sort key: score, fan-in, fan-out, or size (default score)." },
                    "limit": { "type": "integer", "description": "Max symbols to return (default 15, max 200)." }
                }
            }
        },
        {
            "name": "cairn_explore",
            "description": "Build a line-budgeted context pack: search matches, exact source lines, and 1-hop callers/callees/includes.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "repo": repo,
                    "query": { "type": "string", "description": "Search query or target (file:symbol, #id)." },
                    "lang": { "type": "string", "description": "Optional language filter (rust, wgsl, glsl, python, cpp, javascript, typescript, zig)." },
                    "max_symbols": { "type": "integer", "description": "Max symbols to expand with source (default 3, max 8)." },
                    "max_lines": { "type": "integer", "description": "Strict total output line budget (default 140, range 20..=500)." }
                },
                "required": ["query"]
            }
        },
        {
            "name": "cairn_dead",
            "description": "Detect unused callable symbols, dead-code islands, and unreferenced files (read-only). Uses orphan mode by default or reachability tree-shaking when 'from' entries are provided.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "repo": repo,
                    "from": {
                        "description": "Optional entry symbol(s) or file(s) for reachability mode (string or array of strings).",
                        "oneOf": [
                            { "type": "string" },
                            { "type": "array", "items": { "type": "string" } }
                        ]
                    },
                    "lang": { "type": "string", "description": "Optional language filter (rust, wgsl, glsl, python, cpp, javascript, typescript, zig)." },
                    "include_exported": { "type": "boolean", "description": "Include public/exported symbols with 0 internal references (default false)." },
                    "limit": { "type": "integer", "description": "Max symbols to emit (default 40, max 500)." }
                }
            }
        },
        {
            "name": "cairn_trace",
            "description": "Trace shortest call/include path(s) between two symbols or files.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "repo": repo,
                    "from": { "type": "string", "description": "Starting symbol (#id, qualified name, name, file:name, or file path)." },
                    "to": { "type": "string", "description": "Target symbol (#id, qualified name, name, file:name, or file path)." },
                    "max_depth": { "type": "integer", "description": "Maximum path length in hops 1..=15 (default 8)." },
                    "max_paths": { "type": "integer", "description": "Maximum number of distinct paths to return 1..=10 (default 3)." },
                    "snippets": { "type": "boolean", "description": "Include the calling source line snippet at each hop (default false)." },
                    "exact": { "type": "boolean", "description": "Follow only exact/local edges, skipping dynamic and ambiguous fallback edges (default false)." }
                },
                "required": ["from", "to"]
            }
        }
    ])
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::{ExtractedFile, ExtractedSymbol};
    use std::sync::atomic::{AtomicU64, Ordering};

    static TEST_COUNTER: AtomicU64 = AtomicU64::new(0);

    fn temp_test_dir(label: &str) -> PathBuf {
        let id = TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "cairn-mcp-{label}-{}-{id}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    fn path_to_file_uri(path: &Path) -> String {
        let canon = path.canonicalize().unwrap();
        let raw = clean_verbatim_prefix(&canon.to_string_lossy()).replace('\\', "/");
        let prefixed = if raw.starts_with('/') {
            raw
        } else {
            format!("/{raw}")
        };
        let mut encoded = String::from("file://");
        for b in prefixed.bytes() {
            if b.is_ascii_alphanumeric() || matches!(b, b'/' | b'-' | b'_' | b'.' | b'~' | b':') {
                encoded.push(b as char);
            } else {
                encoded.push_str(&format!("%{b:02X}"));
            }
        }
        encoded
    }

    fn multi_repo_server_for_test(cache_dir: &Path, cwd_override: Option<PathBuf>) -> McpServer<'static> {
        std::fs::create_dir_all(cache_dir).unwrap();
        let mut server = McpServer::new_multi_repo(true);
        if let ServerMode::MultiRepo {
            pool,
            cwd_override: slot,
            ..
        } = &mut server.mode
        {
            pool.cache_dir_override = Some(cache_dir.to_path_buf());
            *slot = cwd_override;
        }
        server
    }

    #[test]
    fn mcp_initialize_list_and_call() {
        let mut db = Database::open_in_memory().unwrap();
        let file = ExtractedFile {
            symbols: vec![ExtractedSymbol {
                parent_index: None,
                kind: SymbolKind::Function,
                name: "alpha".to_string(),
                qualified_name: "alpha".to_string(),
                signature: "fn alpha()".to_string(),
                doc: String::new(),
                start_line: 1,
                end_line: 2,
                is_declaration: false,
            }],
            ..Default::default()
        };
        db.replace_file_data("src/lib.rs", Language::Rust, 1, 10, 2, &file)
            .unwrap();

        let root = Path::new(".");

        let init_resp = handle_json_rpc_line(
            r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#,
            root,
            &mut db,
            false,
        )
        .unwrap();
        let init_val: Value = serde_json::from_str(&init_resp).unwrap();
        assert_eq!(init_val["result"]["protocolVersion"], "2024-11-05");
        assert_eq!(init_val["result"]["serverInfo"]["name"], "cairn");

        let notif_resp = handle_json_rpc_line(
            r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#,
            root,
            &mut db,
            false,
        );
        assert!(notif_resp.is_none());

        // Any message without `id` must return None (JSON-RPC 2.0 notification).
        let arbitrary_notif = handle_json_rpc_line(
            r#"{"jsonrpc":"2.0","method":"ping"}"#,
            root,
            &mut db,
            false,
        );
        assert!(arbitrary_notif.is_none());

        let list_resp = handle_json_rpc_line(
            r#"{"jsonrpc":"2.0","id":2,"method":"tools/list"}"#,
            root,
            &mut db,
            false,
        )
        .unwrap();
        let list_val: Value = serde_json::from_str(&list_resp).unwrap();
        let tools = list_val["result"]["tools"].as_array().unwrap();
        assert_eq!(tools.len(), 12);
        for t in tools {
            assert!(
                t["inputSchema"]["properties"]["repo"].is_object(),
                "tool {} missing optional 'repo' schema property",
                t["name"]
            );
        }
        assert!(tools.iter().any(|t| t["name"] == "cairn_diff_impact"));
        assert!(tools.iter().any(|t| t["name"] == "cairn_dead"));
        assert!(tools.iter().any(|t| t["name"] == "cairn_trace"));

        let bad_diff_combo = handle_json_rpc_line(
            r#"{"jsonrpc":"2.0","id":10,"method":"tools/call","params":{"name":"cairn_diff_impact","arguments":{"base":"HEAD","staged":true}}}"#,
            root,
            &mut db,
            false,
        )
        .unwrap();
        let bad_diff_combo_val: Value = serde_json::from_str(&bad_diff_combo).unwrap();
        assert_eq!(bad_diff_combo_val["result"]["isError"], true);

        for (args, expected) in [
            (r#"{"staged":"true"}"#, "'staged' must be a boolean"),
            (r#"{"base":5}"#, "'base' must be a string"),
        ] {
            let req = format!(
                r#"{{"jsonrpc":"2.0","id":12,"method":"tools/call","params":{{"name":"cairn_diff_impact","arguments":{args}}}}}"#
            );
            let resp = handle_json_rpc_line(&req, root, &mut db, false).unwrap();
            let val: Value = serde_json::from_str(&resp).unwrap();
            assert_eq!(val["result"]["isError"], true, "{args}");
            let text = val["result"]["content"][0]["text"].as_str().unwrap();
            assert!(text.contains(expected), "{text}");
        }

        let bad_diff_ref = handle_json_rpc_line(
            r#"{"jsonrpc":"2.0","id":11,"method":"tools/call","params":{"name":"cairn_diff_impact","arguments":{"base":"--output=/tmp/pwn"}}}"#,
            root,
            &mut db,
            false,
        )
        .unwrap();
        let bad_diff_ref_val: Value = serde_json::from_str(&bad_diff_ref).unwrap();
        assert_eq!(bad_diff_ref_val["result"]["isError"], true);

        let call_resp = handle_json_rpc_line(
            r#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"cairn_find","arguments":{"query":"alpha"}}}"#,
            root,
            &mut db,
            false,
        )
        .unwrap();
        let call_val: Value = serde_json::from_str(&call_resp).unwrap();
        let text = call_val["result"]["content"][0]["text"].as_str().unwrap();
        assert!(text.contains("alpha"));

        let bad_lang = handle_json_rpc_line(
            r#"{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"cairn_find","arguments":{"query":"alpha","lang":"cobol"}}}"#,
            root,
            &mut db,
            false,
        )
        .unwrap();
        let bad_lang_val: Value = serde_json::from_str(&bad_lang).unwrap();
        assert_eq!(bad_lang_val["result"]["isError"], true);

        let bad_kind = handle_json_rpc_line(
            r#"{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{"name":"cairn_find","arguments":{"query":"alpha","kind":"banane"}}}"#,
            root,
            &mut db,
            false,
        )
        .unwrap();
        let bad_kind_val: Value = serde_json::from_str(&bad_kind).unwrap();
        assert_eq!(bad_kind_val["result"]["isError"], true);

        // Unknown tool must return JSON-RPC error -32602.
        let unknown_tool = handle_json_rpc_line(
            r#"{"jsonrpc":"2.0","id":6,"method":"tools/call","params":{"name":"does_not_exist","arguments":{}}}"#,
            root,
            &mut db,
            false,
        )
        .unwrap();
        let unknown_val: Value = serde_json::from_str(&unknown_tool).unwrap();
        assert_eq!(unknown_val["error"]["code"], -32602);

        // Invalid UTF-8 bytes must return -32700 parse error without crashing.
        let bad_utf8 = handle_json_rpc_bytes(b"\xff\xfe\n", root, &mut db, false).unwrap();
        let bad_utf8_val: Value = serde_json::from_str(&bad_utf8).unwrap();
        assert_eq!(bad_utf8_val["error"]["code"], -32700);

        // Non-object JSON-RPC messages (scalars, arrays/batches) must return -32600.
        let scalar = handle_json_rpc_line("42", root, &mut db, false).unwrap();
        let scalar_val: Value = serde_json::from_str(&scalar).unwrap();
        assert_eq!(scalar_val["error"]["code"], -32600);

        let arr = handle_json_rpc_line("[1, 2]", root, &mut db, false).unwrap();
        let arr_val: Value = serde_json::from_str(&arr).unwrap();
        assert_eq!(arr_val["error"]["code"], -32600);

        let hotspots_resp = handle_json_rpc_line(
            r#"{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"cairn_hotspots","arguments":{"by":"fan-in","limit":5}}}"#,
            root,
            &mut db,
            false,
        )
        .unwrap();
        let hotspots_val: Value = serde_json::from_str(&hotspots_resp).unwrap();
        let hotspots_text = hotspots_val["result"]["content"][0]["text"].as_str().unwrap();
        assert!(hotspots_text.contains("Hotspots (by fan-in"));
        assert!(hotspots_text.contains("alpha"));

        let bad_sort = handle_json_rpc_line(
            r#"{"jsonrpc":"2.0","id":8,"method":"tools/call","params":{"name":"cairn_hotspots","arguments":{"by":"bogus"}}}"#,
            root,
            &mut db,
            false,
        )
        .unwrap();
        let bad_sort_val: Value = serde_json::from_str(&bad_sort).unwrap();
        assert_eq!(bad_sort_val["result"]["isError"], true);

        let explore_dir = temp_test_dir("explore");
        std::fs::create_dir_all(explore_dir.join("src")).unwrap();
        std::fs::write(explore_dir.join("src/lib.rs"), "fn alpha() {\n    // body\n}\n").unwrap();
        let explore_resp = handle_json_rpc_line(
            r#"{"jsonrpc":"2.0","id":9,"method":"tools/call","params":{"name":"cairn_explore","arguments":{"query":"alpha","max_lines":30}}}"#,
            &explore_dir,
            &mut db,
            false,
        )
        .unwrap();
        let explore_val: Value = serde_json::from_str(&explore_resp).unwrap();
        let explore_text = explore_val["result"]["content"][0]["text"].as_str().unwrap();
        assert!(explore_text.contains("fn alpha()"));
        assert!(explore_text.lines().count() <= 30);
        let _ = std::fs::remove_dir_all(&explore_dir);

        let dead_dir = temp_test_dir("dead");
        std::fs::create_dir_all(dead_dir.join("src")).unwrap();
        std::fs::write(dead_dir.join("src/lib.rs"), "fn unused_helper() {}\n").unwrap();
        let mut dead_db = Database::open_in_memory().unwrap();
        let dead_resp = handle_json_rpc_line(
            r#"{"jsonrpc":"2.0","id":13,"method":"tools/call","params":{"name":"cairn_dead","arguments":{}}}"#,
            &dead_dir,
            &mut dead_db,
            true,
        )
        .unwrap();
        let dead_val: Value = serde_json::from_str(&dead_resp).unwrap();
        assert_ne!(dead_val["result"]["isError"], true);
        let dead_text = dead_val["result"]["content"][0]["text"].as_str().unwrap();
        assert!(dead_text.contains("unused_helper"), "{dead_text}");

        let bad_dead_resp = handle_json_rpc_line(
            r#"{"jsonrpc":"2.0","id":14,"method":"tools/call","params":{"name":"cairn_dead","arguments":{"include_exported":"yes"}}}"#,
            &dead_dir,
            &mut dead_db,
            false,
        )
        .unwrap();
        let bad_dead_val: Value = serde_json::from_str(&bad_dead_resp).unwrap();
        assert_eq!(bad_dead_val["result"]["isError"], true);
        let bad_dead_text = bad_dead_val["result"]["content"][0]["text"].as_str().unwrap();
        assert!(
            bad_dead_text.contains("'include_exported' must be a boolean"),
            "{bad_dead_text}"
        );
        let _ = std::fs::remove_dir_all(&dead_dir);

        let trace_dir = temp_test_dir("trace");
        std::fs::create_dir_all(trace_dir.join("src")).unwrap();
        std::fs::write(
            trace_dir.join("src/lib.rs"),
            "fn entry() {\n    leaf();\n}\nfn leaf() {}\n",
        )
        .unwrap();
        let mut trace_db = Database::open_in_memory().unwrap();
        let trace_resp = handle_json_rpc_line(
            r#"{"jsonrpc":"2.0","id":15,"method":"tools/call","params":{"name":"cairn_trace","arguments":{"from":"entry","to":"leaf","snippets":true}}}"#,
            &trace_dir,
            &mut trace_db,
            true,
        )
        .unwrap();
        let trace_val: Value = serde_json::from_str(&trace_resp).unwrap();
        assert_ne!(trace_val["result"]["isError"], true, "{trace_val}");
        let trace_text = trace_val["result"]["content"][0]["text"].as_str().unwrap();
        assert!(
            trace_text.contains("entry") && trace_text.contains("leaf"),
            "{trace_text}"
        );

        for (args, expected) in [
            (
                r#"{"from":"entry","to":"leaf","max_depth":"8"}"#,
                "'max_depth' must be a non-negative integer",
            ),
            (
                r#"{"from":"entry","to":"leaf","max_paths":-1}"#,
                "'max_paths' must be a non-negative integer",
            ),
            (
                r#"{"from":"entry","to":"leaf","snippets":"yes"}"#,
                "'snippets' must be a boolean",
            ),
            (
                r#"{"from":"entry","to":"leaf","exact":1}"#,
                "'exact' must be a boolean",
            ),
        ] {
            let req = format!(
                r#"{{"jsonrpc":"2.0","id":16,"method":"tools/call","params":{{"name":"cairn_trace","arguments":{args}}}}}"#
            );
            let resp = handle_json_rpc_line(&req, &trace_dir, &mut trace_db, false).unwrap();
            let val: Value = serde_json::from_str(&resp).unwrap();
            assert_eq!(val["result"]["isError"], true, "{args}");
            let text = val["result"]["content"][0]["text"].as_str().unwrap();
            assert!(text.contains(expected), "{text}");
        }
        let _ = std::fs::remove_dir_all(&trace_dir);
    }

    #[test]
    fn mcp_returns_error_when_db_upgraded_to_newer_schema() {
        let dir = temp_test_dir("schema");
        let db_path = dir.join("index.db");
        let mut db = Database::open(&db_path).unwrap();
        db.set_meta("schema_version", "99").unwrap();

        for auto_refresh in [true, false] {
            let resp = handle_json_rpc_line(
                r#"{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"cairn_map","arguments":{}}}"#,
                &dir,
                &mut db,
                auto_refresh,
            )
            .unwrap();
            let val: Value = serde_json::from_str(&resp).unwrap();
            assert_eq!(val["result"]["isError"], true);
            let text = val["result"]["content"][0]["text"].as_str().unwrap();
            assert!(
                text.contains("upgraded to schema version 99"),
                "unexpected error (auto_refresh={auto_refresh}): {text}"
            );
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn multi_repo_roots_list_and_per_call_repo_override() {
        let base = temp_test_dir("multirepo");
        let cache = base.join("cache");
        let repo_a = base.join("Concepts jeu");
        let repo_b = base.join("voxel_engine");
        let repo_c = base.join("other_app");
        for (d, file, src) in [
            (&repo_a, "src/lib.rs", "pub fn alpha_only() {}\n"),
            (&repo_b, "src/chunk.zig", "pub fn beta_voxel() void {}\n"),
            (&repo_c, "src/main.py", "def gamma_py():\n    return 1\n"),
        ] {
            std::fs::create_dir_all(d.join("src")).unwrap();
            std::fs::write(d.join(file), src).unwrap();
        }

        let mut srv = multi_repo_server_for_test(&cache, Some(std::env::temp_dir()));

        // 1. Initialize advertising roots capability.
        let init_out = srv.handle_line(
            r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{"roots":{"listChanged":true}}}}"#,
        );
        assert_eq!(init_out.len(), 1);

        // 2. notifications/initialized triggers server-initiated roots/list.
        let roots_req = srv.handle_line(r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#);
        assert_eq!(roots_req.len(), 1);
        let req_val: Value = serde_json::from_str(&roots_req[0]).unwrap();
        assert_eq!(req_val["method"], "roots/list");
        let req_id_1 = req_val["id"].as_str().unwrap().to_string();

        // 3. Client replies with percent-encoded space path ("Concepts%20jeu").
        let uri_a = path_to_file_uri(&repo_a);
        assert!(uri_a.contains("Concepts%20jeu"), "{uri_a}");
        let ack = srv.handle_line(&json!({
            "jsonrpc": "2.0",
            "id": req_id_1,
            "result": { "roots": [{ "uri": uri_a, "name": "Concepts jeu" }] }
        }).to_string());
        assert!(ack.is_empty(), "must not reply to client response");

        // 4. Default tool call now targets repo_a and reports Repository header in cairn_map.
        let map_a = srv.handle_line(
            r#"{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"cairn_map","arguments":{}}}"#,
        );
        let map_a_text = serde_json::from_str::<Value>(&map_a[0]).unwrap()["result"]["content"][0]
            ["text"]
            .as_str()
            .unwrap()
            .to_string();
        assert!(map_a_text.starts_with("Repository: "), "{map_a_text}");
        assert!(map_a_text.contains("Concepts jeu"), "{map_a_text}");

        let find_a = srv.handle_line(
            r#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"cairn_find","arguments":{"query":"alpha_only"}}}"#,
        );
        assert!(find_a[0].contains("alpha_only"), "{}", find_a[0]);

        // 5. Explicit `repo` override targets repo_c without changing active root.
        let canon_c = repo_c.canonicalize().unwrap();
        let find_c = srv.handle_line(&json!({
            "jsonrpc": "2.0",
            "id": 4,
            "method": "tools/call",
            "params": {
                "name": "cairn_find",
                "arguments": {
                    "repo": canon_c.to_string_lossy(),
                    "query": "gamma_py"
                }
            }
        }).to_string());
        assert!(find_c[0].contains("gamma_py"), "{}", find_c[0]);

        // Active root is still repo_a when `repo` is omitted.
        let still_a = srv.handle_line(
            r#"{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{"name":"cairn_find","arguments":{"query":"alpha_only"}}}"#,
        );
        assert!(still_a[0].contains("alpha_only"), "{}", still_a[0]);

        // 6. Client emits roots/list_changed -> server requests roots/list again -> switches to repo_b.
        let roots_req_2 =
            srv.handle_line(r#"{"jsonrpc":"2.0","method":"notifications/roots/list_changed"}"#);
        assert_eq!(roots_req_2.len(), 1);
        let req_id_2 = serde_json::from_str::<Value>(&roots_req_2[0]).unwrap()["id"]
            .as_str()
            .unwrap()
            .to_string();
        let uri_b = path_to_file_uri(&repo_b);
        let ack2 = srv.handle_line(&json!({
            "jsonrpc": "2.0",
            "id": req_id_2,
            "result": { "roots": [{ "uri": uri_b }] }
        }).to_string());
        assert!(ack2.is_empty());

        // Stale out-of-order response with old req_id_1 must be ignored.
        let _ = srv.handle_line(&json!({
            "jsonrpc": "2.0",
            "id": req_id_1,
            "result": { "roots": [{ "uri": uri_a }] }
        }).to_string());

        let find_b = srv.handle_line(
            r#"{"jsonrpc":"2.0","id":6,"method":"tools/call","params":{"name":"cairn_find","arguments":{"query":"beta_voxel"}}}"#,
        );
        assert!(find_b[0].contains("beta_voxel"), "{}", find_b[0]);

        let _ = std::fs::remove_dir_all(&base);
    }

    #[test]
    fn multi_repo_security_refuses_broad_dirs_relative_paths_and_pinned_escape() {
        let base = temp_test_dir("security");
        let cache = base.join("cache");
        let repo_a = base.join("repo_a");
        let repo_b = base.join("repo_b");
        std::fs::create_dir_all(&repo_a).unwrap();
        std::fs::create_dir_all(&repo_b).unwrap();
        std::fs::write(repo_a.join("a.rs"), "pub fn a() {}\n").unwrap();
        std::fs::write(repo_b.join("b.rs"), "pub fn b() {}\n").unwrap();

        // 1. Multi-repo server launched in temp root (refused dir) with no roots refuses default call.
        let mut srv = multi_repo_server_for_test(&cache, Some(std::env::temp_dir()));
        let no_repo = srv.handle_line(
            r#"{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"cairn_map","arguments":{}}}"#,
        );
        let no_repo_val: Value = serde_json::from_str(&no_repo[0]).unwrap();
        assert_eq!(no_repo_val["result"]["isError"], true);
        assert!(
            no_repo_val["result"]["content"][0]["text"]
                .as_str()
                .unwrap()
                .contains("no repository selected")
        );

        // 2. Relative path, non-string, control/bidi chars, and broad/system dirs are rejected.
        for bad_arg in [
            json!("relative/path"),
            json!(123),
            json!("/tmp/evil\u{202e}path"),
            json!("/tmp/evil\npath"),
            json!(std::env::temp_dir().to_string_lossy().to_string()),
        ] {
            let resp = srv.handle_line(&json!({
                "jsonrpc": "2.0",
                "id": 2,
                "method": "tools/call",
                "params": { "name": "cairn_map", "arguments": { "repo": bad_arg } }
            }).to_string());
            let val: Value = serde_json::from_str(&resp[0]).unwrap();
            assert_eq!(val["result"]["isError"], true, "expected error for {bad_arg}");
        }

        #[cfg(unix)]
        for sys_dir in ["/", "/etc", "/proc"] {
            if Path::new(sys_dir).is_dir() {
                let resp = srv.handle_line(&json!({
                    "jsonrpc": "2.0",
                    "id": 3,
                    "method": "tools/call",
                    "params": { "name": "cairn_map", "arguments": { "repo": sys_dir } }
                }).to_string());
                let val: Value = serde_json::from_str(&resp[0]).unwrap();
                assert_eq!(val["result"]["isError"], true, "expected refusal for {sys_dir}");
            }
        }

        if let Some(home) = std::env::var_os("HOME").or_else(|| std::env::var_os("USERPROFILE"))
            && Path::new(&home).is_dir()
        {
            let resp = srv.handle_line(&json!({
                "jsonrpc": "2.0",
                "id": 4,
                "method": "tools/call",
                "params": { "name": "cairn_map", "arguments": { "repo": Path::new(&home).to_string_lossy() } }
            }).to_string());
            let val: Value = serde_json::from_str(&resp[0]).unwrap();
            assert_eq!(val["result"]["isError"], true, "home directory must be refused");
        }

        // 3. Pinned server allows same repo, rejects switching to a different repo.
        let mut pinned_db = Database::open_in_memory().unwrap();
        let mut pinned = McpServer::new_pinned(&repo_a, &mut pinned_db, true);
        let ok_same = pinned.handle_line(&json!({
            "jsonrpc": "2.0",
            "id": 5,
            "method": "tools/call",
            "params": {
                "name": "cairn_map",
                "arguments": { "repo": repo_a.canonicalize().unwrap().to_string_lossy() }
            }
        }).to_string());
        let ok_val: Value = serde_json::from_str(&ok_same[0]).unwrap();
        assert_ne!(ok_val["result"]["isError"], true, "{ok_val}");

        let bad_switch = pinned.handle_line(&json!({
            "jsonrpc": "2.0",
            "id": 6,
            "method": "tools/call",
            "params": {
                "name": "cairn_map",
                "arguments": { "repo": repo_b.canonicalize().unwrap().to_string_lossy() }
            }
        }).to_string());
        let bad_val: Value = serde_json::from_str(&bad_switch[0]).unwrap();
        assert_eq!(bad_val["result"]["isError"], true);
        assert!(
            bad_val["result"]["content"][0]["text"]
                .as_str()
                .unwrap()
                .contains("pinned")
        );

        let _ = std::fs::remove_dir_all(&base);
    }

    #[test]
    fn multi_repo_db_pool_evicts_lru_and_file_uri_validation() {
        // URI validation edge cases.
        assert!(parse_file_uri("https://example.com/repo").is_none());
        assert!(parse_file_uri("file://evil.host/tmp/repo").is_none());
        assert!(parse_file_uri("file:///tmp/bad%00path").is_none());
        assert!(parse_file_uri("file:///tmp/bad%ZZpath").is_none());
        assert!(parse_file_uri("file:///tmp/bad%FFpath").is_none());
        assert!(parse_file_uri("file:///tmp/bad%2").is_none());
        #[cfg(unix)]
        {
            assert_eq!(
                parse_file_uri("file:///tmp/Concepts%20jeu"),
                Some(PathBuf::from("/tmp/Concepts jeu"))
            );
            assert_eq!(
                parse_file_uri("file://localhost/tmp/my%20repo?q=1#frag"),
                Some(PathBuf::from("/tmp/my repo"))
            );
        }

        // DbPool LRU cap (MAX_CACHED_DBS = 8): querying 10 distinct repos succeeds and bounds cache.
        let base = temp_test_dir("pool");
        let cache = base.join("cache");
        let mut srv = multi_repo_server_for_test(&cache, Some(std::env::temp_dir()));
        for i in 0..(MAX_CACHED_DBS + 2) {
            let repo = base.join(format!("repo_{i}"));
            std::fs::create_dir_all(&repo).unwrap();
            std::fs::write(repo.join("lib.rs"), format!("pub fn fn_{i}() {{}}\n")).unwrap();
            let resp = srv.handle_line(&json!({
                "jsonrpc": "2.0",
                "id": i + 1,
                "method": "tools/call",
                "params": {
                    "name": "cairn_find",
                    "arguments": {
                        "repo": repo.canonicalize().unwrap().to_string_lossy(),
                        "query": format!("fn_{i}")
                    }
                }
            }).to_string());
            assert!(resp[0].contains(&format!("fn_{i}")), "{}", resp[0]);
        }
        if let ServerMode::MultiRepo { pool, .. } = &srv.mode {
            assert_eq!(pool.entries.len(), MAX_CACHED_DBS);
        } else {
            panic!("expected MultiRepo mode");
        }

        let _ = std::fs::remove_dir_all(&base);
    }

    fn announce_roots(srv: &mut McpServer<'_>, method: &str, uris: &[String]) {
        let asked = srv.handle_line(&json!({ "jsonrpc": "2.0", "method": method }).to_string());
        let id = serde_json::from_str::<Value>(&asked[0]).unwrap()["id"].clone();
        let roots: Vec<Value> = uris.iter().map(|uri| json!({ "uri": uri })).collect();
        let answer = json!({ "jsonrpc": "2.0", "id": id, "result": { "roots": roots } });
        assert!(srv.handle_line(&answer.to_string()).is_empty());
    }

    /// Calls `cairn_map` and returns (is an error, text).
    fn call_map(srv: &mut McpServer<'_>, args: Value) -> (bool, String) {
        let resp = srv.handle_line(&json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "tools/call",
            "params": { "name": "cairn_map", "arguments": args }
        }).to_string());
        let val: Value = serde_json::from_str(&resp[0]).unwrap();
        (
            val["result"]["isError"] == true,
            val["result"]["content"][0]["text"].as_str().unwrap().to_string(),
        )
    }

    const INIT_WITH_ROOTS: &str = r#"{"jsonrpc":"2.0","id":0,"method":"initialize","params":{"capabilities":{"roots":{}}}}"#;

    #[test]
    fn multi_repo_never_answers_about_another_project() {
        let base = temp_test_dir("wrong-repo");
        let cache = base.join("cache");
        let [cwd, repo_a, repo_b] = ["cwd_project", "repo_a", "repo_b"].map(|name| {
            let dir = base.join(name);
            std::fs::create_dir_all(dir.join(".git")).unwrap();
            std::fs::write(dir.join("lib.rs"), "pub fn f() {}\n").unwrap();
            dir
        });
        let uri_a = path_to_file_uri(&repo_a);
        let uri_b = path_to_file_uri(&repo_b);

        // 1. A call that comes before the answer to `roots/list` is refused, not guessed.
        let mut srv = multi_repo_server_for_test(&cache, Some(cwd.clone()));
        srv.handle_line(INIT_WITH_ROOTS);
        let (err, text) = call_map(&mut srv, json!({}));
        assert!(err && text.contains("not reported its workspace folder yet"), "{text}");
        let asked = srv.handle_line(r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#);
        let (err, text) = call_map(&mut srv, json!({}));
        assert!(err && text.contains("not reported its workspace folder yet"), "{text}");
        // An explicit `repo` does not depend on the answer.
        let (err, text) = call_map(&mut srv, json!({ "repo": repo_b.to_string_lossy() }));
        assert!(!err && text.contains("repo_b"), "{text}");
        // A client that cannot list its roots gets the working directory.
        let id = serde_json::from_str::<Value>(&asked[0]).unwrap()["id"].clone();
        srv.handle_line(
            &json!({ "jsonrpc": "2.0", "id": id, "error": { "code": -32601, "message": "no" } })
                .to_string(),
        );
        let (err, text) = call_map(&mut srv, json!({}));
        assert!(!err && text.contains("cwd_project"), "{text}");

        // 2. While a new list is awaited, the old root is no longer trusted.
        announce_roots(&mut srv, "notifications/roots/list_changed", std::slice::from_ref(&uri_a));
        assert!(call_map(&mut srv, json!({})).1.contains("repo_a"));
        srv.handle_line(r#"{"jsonrpc":"2.0","method":"notifications/roots/list_changed"}"#);
        assert!(call_map(&mut srv, json!({})).0);

        // 3. A root deleted during the session gives neither the next root nor the cwd.
        announce_roots(&mut srv, "notifications/roots/list_changed", &[uri_a, uri_b.clone()]);
        assert!(call_map(&mut srv, json!({})).1.contains("repo_a"));
        std::fs::remove_dir_all(&repo_a).unwrap();
        let (err, text) = call_map(&mut srv, json!({}));
        assert!(err && text.contains("repo_a' reported by the MCP client is no longer"), "{text}");
        announce_roots(&mut srv, "notifications/roots/list_changed", std::slice::from_ref(&uri_b));
        assert!(call_map(&mut srv, json!({})).1.contains("repo_b"));

        // 4. An invalid folder given by `initialize` is refused too; an empty one counts for none.
        let missing = format!("{uri_b}-missing");
        for (params, expected) in [
            (json!({ "rootUri": missing }), None),
            (json!({ "workspaceFolders": [{ "uri": missing }] }), None),
            (json!({ "rootUri": uri_b }), Some("repo_b")),
            (json!({ "rootUri": "" }), Some("cwd_project")),
            (json!({ "rootUri": null }), Some("cwd_project")),
        ] {
            let mut srv = multi_repo_server_for_test(&cache, Some(cwd.clone()));
            let init = json!({ "jsonrpc": "2.0", "id": 0, "method": "initialize", "params": params });
            srv.handle_line(&init.to_string());
            let (err, text) = call_map(&mut srv, json!({}));
            match expected {
                Some(name) => assert!(!err && text.contains(name), "{params}: {text}"),
                None => assert!(err && text.contains("not valid project"), "{params}: {text}"),
            }
        }

        let _ = std::fs::remove_dir_all(&base);
    }

    #[test]
    fn multi_repo_uses_the_working_directory_only_when_it_is_a_project() {
        let base = temp_test_dir("cwd");
        let cache = base.join("cache");
        let dir = base.join("somewhere");
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("script.py"), "def f():\n    pass\n").unwrap();

        let mut srv = multi_repo_server_for_test(&cache, Some(dir.clone()));
        let (err, text) = call_map(&mut srv, json!({}));
        assert!(err && text.contains("no repository selected"), "{text}");
        // The same folder is accepted when it is asked for.
        assert!(!call_map(&mut srv, json!({ "repo": dir.to_string_lossy() })).0);

        // `.git` is a file in a git worktree.
        for marker in [".git", "Cargo.toml", "pyproject.toml", "build.zig"] {
            std::fs::write(dir.join(marker), "").unwrap();
            let (err, text) = call_map(&mut srv, json!({}));
            assert!(!err && text.contains("somewhere"), "{marker}: {text}");
            std::fs::remove_file(dir.join(marker)).unwrap();
        }
        assert!(call_map(&mut srv, json!({})).0);

        let _ = std::fs::remove_dir_all(&base);
    }

    #[cfg(unix)]
    #[test]
    fn refused_roots_keep_projects_of_the_root_user() {
        for (path, refused) in [
            ("/root", true),
            ("/root/proj", false),
            ("/home", true),
            ("/etc/nixos", true),
            ("/proc/1", true),
        ] {
            assert_eq!(is_refused_repo_root(Path::new(path)), refused, "{path}");
        }
    }
}
