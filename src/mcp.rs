use std::io::{self, BufRead, Write};
use std::path::Path;

use anyhow::Result;
use serde_json::{Value, json};

use crate::db::Database;
use crate::git::DiffScope;
use crate::model::{HotspotSort, Language, SymbolKind};
use crate::query;
use crate::scanner;

pub fn run_mcp_server(repo_root: &Path, db: &mut Database, auto_refresh: bool) -> Result<()> {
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
        if let Some(resp) = handle_json_rpc_bytes(&buf, repo_root, db, auto_refresh) {
            writeln!(out, "{resp}")?;
            out.flush()?;
        }
    }
    Ok(())
}

pub fn handle_json_rpc_bytes(
    raw: &[u8],
    repo_root: &Path,
    db: &mut Database,
    auto_refresh: bool,
) -> Option<String> {
    let line = match std::str::from_utf8(raw) {
        Ok(s) => s,
        Err(err) => {
            return Some(
                json!({
                    "jsonrpc": "2.0",
                    "id": Value::Null,
                    "error": { "code": -32700, "message": format!("invalid UTF-8: {err}") }
                })
                .to_string(),
            );
        }
    };
    if line.trim().is_empty() {
        return None;
    }
    handle_json_rpc_line(line, repo_root, db, auto_refresh)
}

pub fn handle_json_rpc_line(
    line: &str,
    repo_root: &Path,
    db: &mut Database,
    auto_refresh: bool,
) -> Option<String> {
    let req: Value = match serde_json::from_str(line) {
        Ok(v) => v,
        Err(err) => {
            return Some(
                json!({
                    "jsonrpc": "2.0",
                    "id": Value::Null,
                    "error": { "code": -32700, "message": format!("parse error: {err}") }
                })
                .to_string(),
            );
        }
    };

    if !req.is_object() {
        return Some(
            json!({
                "jsonrpc": "2.0",
                "id": Value::Null,
                "error": { "code": -32600, "message": "invalid request: expected JSON object" }
            })
            .to_string(),
        );
    }

    // Per JSON-RPC 2.0, messages without an `id` field are notifications
    // and MUST NOT receive a response.
    let id = req.get("id")?.clone();
    let method = req.get("method").and_then(|v| v.as_str()).unwrap_or("");
    if method.starts_with("notifications/") {
        return None;
    }

    let result = match method {
        "initialize" => Ok(json!({
            "protocolVersion": "2024-11-05",
            "capabilities": { "tools": {} },
            "serverInfo": {
                "name": "cairn",
                "version": env!("CARGO_PKG_VERSION")
            }
        })),
        "ping" => Ok(json!({})),
        "tools/list" => Ok(json!({ "tools": tool_definitions() })),
        "tools/call" => {
            let params = req.get("params").cloned().unwrap_or(Value::Null);
            let name = params.get("name").and_then(|v| v.as_str()).unwrap_or("");
            let args = params.get("arguments").cloned().unwrap_or_else(|| json!({}));

            if !is_known_tool(name) {
                Err((-32602, format!("unknown tool: {name}")))
            } else {
                let prep = if auto_refresh {
                    scanner::scan_repo(repo_root, db, false).map(|_| ())
                } else {
                    db.check_schema()
                };

                match prep.and_then(|()| dispatch_tool(name, &args, repo_root, db)) {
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
    Some(response.to_string())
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
            let limit = args.get("limit").and_then(|v| v.as_u64()).unwrap_or(20).clamp(1, 500) as usize;
            query::cmd_map(db, limit)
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
            let limit = args.get("limit").and_then(|v| v.as_u64()).unwrap_or(25).clamp(1, 500) as usize;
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
            let limit = args.get("limit").and_then(|v| v.as_u64()).unwrap_or(40).clamp(1, 500) as usize;
            query::cmd_callers(db, target, depth, limit)
        }
        "cairn_callees" => {
            let target = req_str(args, "target")?;
            let depth = args.get("depth").and_then(|v| v.as_u64()).unwrap_or(1) as usize;
            let limit = args.get("limit").and_then(|v| v.as_u64()).unwrap_or(40).clamp(1, 500) as usize;
            query::cmd_callees(db, target, depth, limit)
        }
        "cairn_impact" => {
            let target = req_str(args, "target")?;
            let depth = args.get("depth").and_then(|v| v.as_u64()).unwrap_or(3) as usize;
            let limit = args.get("limit").and_then(|v| v.as_u64()).unwrap_or(60).clamp(1, 500) as usize;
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

fn tool_definitions() -> Value {
    json!([
        {
            "name": "cairn_map",
            "description": "Compact repository overview: indexed counts, languages, top directories, and entry points.",
            "inputSchema": {
                "type": "object",
                "properties": {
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
        assert_eq!(list_val["result"]["tools"].as_array().unwrap().len(), 12);
        assert!(
            list_val["result"]["tools"]
                .as_array()
                .unwrap()
                .iter()
                .any(|t| t["name"] == "cairn_diff_impact")
        );
        assert!(
            list_val["result"]["tools"]
                .as_array()
                .unwrap()
                .iter()
                .any(|t| t["name"] == "cairn_dead")
        );
        assert!(
            list_val["result"]["tools"]
                .as_array()
                .unwrap()
                .iter()
                .any(|t| t["name"] == "cairn_trace")
        );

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

        let explore_dir = std::env::temp_dir().join(format!("cairn-mcp-explore-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&explore_dir);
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

        let dead_dir = std::env::temp_dir().join(format!("cairn-mcp-dead-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dead_dir);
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

        let trace_dir = std::env::temp_dir().join(format!("cairn-mcp-trace-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&trace_dir);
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
        let dir = std::env::temp_dir().join(format!("cairn-mcp-schema-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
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
}
