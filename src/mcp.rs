use std::io::{self, BufRead, Write};
use std::path::Path;

use anyhow::Result;
use serde_json::{Value, json};

use crate::db::Database;
use crate::model::{Language, SymbolKind};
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
                if auto_refresh
                    && let Err(err) = scanner::scan_repo(repo_root, db, false)
                {
                    eprintln!("cairn mcp: auto-refresh error: {err}");
                }

                match dispatch_tool(name, &args, repo_root, db) {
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
                    anyhow::anyhow!("unknown language '{s}' (expected rust, wgsl, or python)")
                })?),
                None => None,
            };
            let kind = match args.get("kind").and_then(|v| v.as_str()) {
                Some(s) => Some(SymbolKind::from_str_loose(s).ok_or_else(|| {
                    anyhow::anyhow!(
                        "unknown kind '{s}' (expected fn, method, shader, struct, class, enum, trait, impl, type, const, static, binding, mod, or macro)"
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
                    "lang": { "type": "string", "description": "Optional language filter (rust, wgsl, python)." },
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
            "description": "Find incoming callers (and Rust include_str! links for WGSL files) of a symbol.",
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
            }],
            edges: vec![],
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
        assert_eq!(list_val["result"]["tools"].as_array().unwrap().len(), 7);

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
            r#"{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"cairn_find","arguments":{"query":"alpha","lang":"ts"}}}"#,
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
    }
}
