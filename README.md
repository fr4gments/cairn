# cairn

Lightweight SQLite code-graph and symbol index for AI coding agents (**CLI + MCP**).

Instead of burning thousands of tokens reading entire 1,000+ line source files just to locate a function or trace callers, `cairn` indexes a repository into a local SQLite database stored **outside** the repository (`$XDG_CACHE_HOME/cairn/<hash>.db`, fallback `~/.cache/cairn/<hash>.db`, mode `0600`) using **tree-sitter + FTS5 + a call/include graph**, and serves compact, token-efficient answers to agents and developers.

- **Single fast Rust binary** — no daemons, no LSP servers, no Python/Node runtime required.
- **Incremental auto-refresh** — checks `(mtime, size)` in a few milliseconds before each query so the index never goes stale.
- **Cross-file Rust ↔ WGSL linking** — resolves `include_str!`, `include_bytes!`, `include!` (including nested calls inside `concat!(...)`) and links WGSL calls across concatenated shader modules.
- **Dual interface** — compact plain-text CLI and stdio JSON-RPC 2.0 **MCP server** sharing the same query engine.

## Status (v0.7)

Supported languages:
- **Rust** (`.rs`) — structs, enums, traits, impls, functions, methods, consts, statics, modules, macros, type aliases, calls (with `Self::` rewriting, `f::<T>()` turbofish calls, and `module::fn()`, `crate::`, `super::`, `self::` paths), `use` imports, and `include_*!` links.
- **WGSL** (`.wgsl`) — shader stages (`@vertex`, `@fragment`, `@compute`), functions, structs, `@group/@binding` uniforms/textures, consts, aliases, user function calls (with intrinsic filtering), and uniform/binding reads.
- **Python** (`.py`, `.pyi`) — classes, functions (including `async def` and decorators), methods (with `self.`/`cls.` rewriting to `Class::method`), uppercase constants, docstrings, calls (with builtin filtering), and `import` statements.
- **C++** (`.cpp`, `.cc`, `.cxx`, `.c++`, `.hpp`, `.hh`, `.hxx`, `.h++`, `.h`, `.ipp`, `.tpp`, `.inl`) — namespaces, classes, structs, unions, enums, templates, functions, methods (including out-of-line `Class::method` and header declarations), type aliases (`using` / `typedef`), `#define` constants/macros, calls (with `this->` rewriting and stdlib noise filtering), and `#include "..."` cross-file links.
- **JavaScript** (`.js`, `.mjs`, `.cjs`, `.jsx`) — functions, async/generator functions, arrow/function expressions, classes, methods, class arrow fields, uppercase/exported constants, CommonJS `exports.*` / `module.exports.*` and `require(...)`, ESM `import`/`export ... from`, dynamic `import(...)`, JSX component render edges, `this.` rewriting, and global/prototype noise filtering.
- **TypeScript / TSX** (`.ts`, `.mts`, `.cts`, `.tsx`, `.d.ts`) — everything from JavaScript plus interfaces, type aliases, enums, namespaces, overload/abstract/ambient declarations (`is_declaration`), NodeNext `.js`→`.ts` remapping, extensionless & `index.*` barrel resolution, and JS↔TS cross-file call linking.

Planned languages (pluggable via `LanguageExtractor` in `src/extract/mod.rs`):
- C, HTML/CSS, Assembly.

Known limitations:
- **Inherited methods**: `this.` / `self.` / `this->` calls (JS/TS, Python, C++) are qualified to the enclosing class (`Sub::method`) without walking inheritance hierarchies, so `callers Base::method` will not include calls made on a subclass instance via `this.method()`.
- TypeScript `export import x = require(...)` re-export syntax does not emit an include/import edge.
- **Rust re-exports**: a function called through a `pub use` path (`crate::dial()` for `net::tcp::dial`) stays unresolved; a plain `dial()` call is linked.
- **Dead-code analysis scope**:
  - `cairn dead` cannot see callers located in non-UTF-8, HTML/template (e.g. `.html`/`.astro`/`.svelte`), `.gitignored`, or >16 MiB files.
  - In default orphan mode, functions called only by tests are treated as referenced and not flagged; pass `--from <entry>` to surface code unreachable from production entry points.

## Benchmarks

Single native release binary: **15 MB** (6 bundled tree-sitter grammars: Rust, WGSL, Python, C++, JavaScript, TypeScript/TSX — no runtime, no background daemon).

Measured on Linux x86-64 (release build, median of 3–5 runs; timings originally collected on v0.2.0–v0.3.0, with the 4,000-file workload verified equivalent on v0.4.0):

| Workload | Cold scan | Single-file edit (incremental) | Warm no-change check | Query (`find` / `callers` / `impact` / `explore`) | Index size |
|---|---:|---:|---:|---:|---:|
| **4,000 Rust files** (40,000 call edges) | **591 ms** | **16.9 ms** | **16.1 ms** | **2.2 – 3.4 ms** | **6.1 MB** |
| **303 mixed files** (226 Rust, 66 WGSL, 11 Python — 6,857 symbols, 35,865 edges) | **901 ms** | **17.9 ms** | **4.0 ms** | — | **7.6 MB** |
| **293 mixed files** (284 Python, 9 Rust — 4,079 symbols, 20,485 edges) | **539 ms** | **27.1 ms** *(3,231-line file)* | **6.2 ms** | **2.1 – 3.3 ms** (`hotspots`: **16.7 ms**) | **5.2 MB** |

### Token Efficiency (Context Reduction)

Estimated token footprint (`chars / 4`) on real navigation tasks across the two mixed codebases above, comparing **reading the involved source files in full** vs. **`cairn` queries**:

| Task | Involved files | Full-file read | With `cairn` | Reduction |
|---|---:|---:|---:|---:|
| Inspect a WGSL function + WGSL caller + Rust `include_str!` (`explore`) | 3 files (2,505 lines) | ~24,708 tok | **~286 tok** | **-98.8%** (86×) |
| Find + show + 2-hop blast radius of a Rust method (`find` + `show` + `impact`) | 12 files (13,672 lines) | ~144,024 tok | **~988 tok** | **-99.3%** (146×) |
| Outline a 3,231-line Python file + show 1 method (`outline` + `show`) | 1 file (3,231 lines) | ~37,303 tok | **~2,050 tok** | **-94.5%** (18×) |
| Locate & inspect 1 method + callers in a 3,231-line Python file (`explore`) | 1 file (3,231 lines) | ~37,303 tok | **~172 tok** | **-99.5%** (217×) |
| Inspect a Python method + 1-hop callers (`explore`) | 3 files (1,300 lines) | ~13,044 tok | **~488 tok** | **-96.3%** (27×) |

> *Note: baselines compare against reading the involved files in full. Compared to agents using `grep` plus targeted line-range reads, net savings are smaller because `grep` already avoids full-file reads, while `explore` still cuts round-trips by collapsing search, source slicing, and 1-hop call-graph lookup into a single call.*

## Install

```bash
cargo build --release
cp target/release/cairn ~/.local/bin/cairn
```

> The index is stored outside the repository in `$XDG_CACHE_HOME/cairn/<hash>.db` (mode `0600`), so no `.gitignore` changes are needed and untrusted cloned repositories cannot plant or tamper with the database.

## CLI Quickstart

```bash
# Initial scan (creates $XDG_CACHE_HOME/cairn/<hash>.db)
cairn --repo /path/to/repo scan

# Repo overview: languages, top directories, entry points
cairn --repo /path/to/repo map

# List symbols in a file with IDs and exact line ranges
cairn --repo /path/to/repo outline vol.wgsl

# Fast FTS5 search (supports --lang and --kind filters)
cairn --repo /path/to/repo find painted_incidence
cairn --repo /path/to/repo find wet_surface --lang wgsl --kind fn

# Read ONLY a symbol's exact source lines from disk
cairn --repo /path/to/repo show peint.wgsl:painted_incidence

# Trace incoming callers (and Rust include_str! links for WGSL files)
cairn --repo /path/to/repo callers mineral_air

# Trace outgoing calls/references
cairn --repo /path/to/repo callees cliff

# Transitive blast radius grouped by file
cairn --repo /path/to/repo impact painted_incidence
cairn --repo /path/to/repo impact --diff
cairn --repo /path/to/repo impact --diff --staged
cairn --repo /path/to/repo impact --diff --base main        # working tree vs main
cairn --repo /path/to/repo impact --diff --base main...HEAD # only what the branch changed

# Coupling and size hotspots (fan-in, fan-out, line count) plus largest files
cairn --repo /path/to/repo hotspots
cairn --repo /path/to/repo hotspots --by fan-in --lang wgsl --limit 10

# Detect unused callable symbols, dead-code islands, and unreferenced files
cairn --repo /path/to/repo dead
cairn --repo /path/to/repo dead --include-exported
cairn --repo /path/to/repo dead --from main

# Single-shot line-budgeted context pack (search + exact source + 1-hop graph)
cairn --repo /path/to/repo explore "wet surface"
cairn --repo /path/to/repo explore peint.wgsl:painted_incidence --max-lines 80
```

All query commands automatically refresh changed files before running (pass `--no-refresh` to skip).

## Reviewing a Diff

`cairn impact --diff` maps changed lines to symbols, then lists their callers:

```text
Changed symbols (2 across 2 files):
  #4 | fn     | src/store.py:L1-L2 | load
  #1 | fn     | src/new.py:L1-L2 | fresh
Removed/renamed symbols (2):
  fn     | src/store.py:L4-L5 | save
  fn     | src/store.py:L7-L8 | parse
Changed files not analyzed (1; ignored, skipped, too large or unreadable):
  gen/api.py
Affected callers:
  src/app.py:
    L5 main -> save [removed] (d=1, unresolved)
    L4 main -> load (d=1, exact)
    L6 main -> parse [removed] (d=1, possible: now linked to parse in src/other.py)
```

- `[removed]` — still calls a function that was deleted or renamed.
- `possible: now linked to …` — may be broken too: the removed function has a namesake in another file, and only the name matches.
- `Changed files not analyzed` — `cairn` knows nothing about these changes; **review them by hand**.

Untracked files are included by default, but not with `--staged` or `--base`. Filters, hooks, and external diff commands configured in the repository are never executed (`cairn` refuses to run if more than 256 git filters are configured).

## Automatic Index Updates

The index updates **automatically on every query** (both CLI commands and MCP tool calls) — it does **not** depend on Git commits or manual rescans.

Before executing a query, `cairn` compares each file's `(mtime, size)` against its SQLite cache in a few milliseconds and only re-indexes added, modified, or deleted files. Each scan runs inside a single atomic `IMMEDIATE` transaction with **incremental edge resolution** — editing a file only re-resolves outgoing edges from changed files and incoming edges matching changed/added/removed symbols (falling back to full resolution only for cold scans or bulk changes affecting ≥25% of the repo).

- `cairn scan --force` — rebuild the entire index from scratch.
- `--no-refresh` — skip the automatic check for a query.

### Global flags
- `--repo <PATH>` — repository root (default: `.`)
- `--db <PATH>` — custom SQLite path (default: `$XDG_CACHE_HOME/cairn/<hash>.db`)
- `--no-refresh` — skip incremental refresh before queries

## MCP Server Setup

Run `cairn` as a stdio MCP server exposing 11 tools (`cairn_map`, `cairn_outline`, `cairn_find`, `cairn_show`, `cairn_callers`, `cairn_callees`, `cairn_impact`, `cairn_diff_impact`, `cairn_hotspots`, `cairn_explore`, `cairn_dead`):

```json
{
  "mcpServers": {
    "cairn": {
      "command": "cairn",
      "args": ["--repo", "/path/to/your/repo", "mcp"]
    }
  }
}
```

## Prompt Snippet for AI Agents (`AGENTS.md` / `CLAUDE.md`)

```text
Code navigation: `cairn` is installed globally with a SQLite index stored outside the repo that refreshes automatically on every query (no manual scan needed).
Before reading large `.rs`, `.wgsl`, `.py`, `.cpp`/`.hpp`, `.js`/`.jsx`, or `.ts`/`.tsx` files, locate symbols and dependencies with:
- `cairn explore "<query>"` (single-shot context pack: search + exact source + 1-hop callers/callees/includes, strictly line-budgeted)
- `cairn find <query>` / `cairn outline <file>`
- `cairn show <file:symbol>` (reads only the symbol's exact lines; prefer `file:symbol` over `#id`)
- `cairn callers <symbol>` / `cairn callees <symbol>` / `cairn impact <symbol>`
- `cairn impact --diff [--staged | --base <ref>]` (aggregated blast radius of modified symbols from `git diff`)
- `cairn hotspots [--by score|fan-in|fan-out|size]` (coupling and size radar)
- `cairn dead [--include-exported | --from <entry>]` (unused symbols, dead-code islands, unreferenced files)
```

## Adding a New Language

1. Add a variant to `Language` in `src/model.rs` (`as_str`, `from_extension`, `from_str_loose`).
2. Create `src/extract/<lang>.rs` implementing `LanguageExtractor`:
   ```rust
   pub trait LanguageExtractor {
       fn language(&self) -> Language;
       fn extract(&self, source: &str) -> anyhow::Result<ExtractedFile>;
   }
   ```
3. Register the module and match arm in `src/extract/mod.rs`.

## Architecture

- `src/model.rs` — normalized symbol, edge, and report types.
- `src/extract/` — pluggable tree-sitter extractors (`rust.rs`, `wgsl.rs`, `python.rs`, `cpp.rs`, `js.rs`).
- `src/db.rs` — SQLite schema (`meta`, `files`, `symbols`, `edges`, `symbols_fts` FTS5) + cross-file edge resolver.
- `src/scanner.rs` — `.gitignore`-aware incremental scanner (`ignore` crate).
- `src/git.rs` — hardened `git diff` runner and unified-diff hunk parser.
- `src/dead.rs` — unused symbol, dead-code island, and unreferenced file detector (orphan and `--from` reachability modes).
- `src/query.rs` — target resolver and compact plain-text formatters.
- `src/mcp.rs` — newline-delimited JSON-RPC 2.0 MCP server over stdio.
- `src/main.rs` — `clap` CLI entrypoint.

## License

MIT + NO CLAUDE License (MITNC-1.0) (`LicenseRef-MITNC-1.0`) — see [LICENSE](LICENSE).
