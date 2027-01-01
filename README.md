# cairn

**Your coding agent opens file after file to answer "who calls this?". `cairn` answers from a local code graph, in one call.**

One Rust binary that indexes your repository into SQLite and gives short answers, with files and line numbers, over **MCP** or the command line. Works with Rust, Python, C++, JavaScript, TypeScript, Zig, WGSL and GLSL. No daemon, no network access, nothing written to your repository. No agent required either: every query is a plain CLI command you can run yourself.

**[Download the latest release](https://github.com/fr4gments/cairn/releases/latest)** for Linux (x86_64, arm64), macOS (Apple silicon, Intel) or Windows (x86_64).

![Terminal demo: cairn trace shows the five calls between the MCP server and the git code, then cairn impact --diff lists the callers broken by a renamed function](docs/demo.gif)

*"How does an MCP request reach the git code?"*, asked on `cairn`'s own source:

| How the agent finds out | Calls | Tokens read |
|---|---:|---:|
| Reads the 3 files in full | 3 | ~47,900 |
| Runs `grep` for each function on the path, then reads that function | 12 | ~12,000 |
| `cairn trace run_mcp_server collect_git_diff --snippets` | **1** | **~235** |

*Measured on v0.8.0, with tokens estimated as `chars / 4`. The `grep` row is a best case: every search finds the right function first time. See [more tasks](#token-efficiency-context-reduction) and [speed benchmarks](#benchmarks).*

## Quick Start

1. **Get the binary.** Download a [prebuilt release](https://github.com/fr4gments/cairn/releases/latest) (no Rust toolchain needed, [commands and checksums here](#1-prebuilt-binaries-github-releases)), or build it with Cargo:

   ```bash
   cargo install --git https://github.com/fr4gments/cairn --locked
   ```

2. **Ask something.** The first query builds the index:

   ```bash
   cd your-project
   cairn map                      # repository overview
   cairn explore "parse config"   # search + source + callers, in one answer
   ```

3. **Connect your agent** (optional). Print a global multi-repo config (works across all projects via MCP `roots/list` or per-call `repo`), or pin a single repository:

   ```bash
   cairn mcp-config --global      # one global MCP server for all repositories
   cairn mcp-config               # or pin to the current repository only
   ```

   Then add the [prompt snippet](#prompt-snippet-for-ai-agents-agentsmd--claudemd) to your agent's instructions, so it asks `cairn` before opening large files.

## Key Capabilities (CLI & 12 MCP Tools)

| CLI command | MCP tool | What it answers |
|---|---|---|
| `explore "<query>"` | `cairn_explore` | Single-shot line-budgeted context pack (search + exact source + 1-hop graph) |
| `trace <from> <to>` | `cairn_trace` | Shortest call/include path(s) across files and languages (`--snippets`, `--exact`) |
| `impact --diff` | `cairn_diff_impact` | Aggregated blast radius of a `git diff`, including deleted/renamed & untracked files |
| `dead` *(alias `unused`)* | `cairn_dead` | Unused callables, dead-code islands, and unreferenced files (orphan or `--from` mode) |
| `hotspots` | `cairn_hotspots` | Coupling and size radar (`score`, `fan-in`, `fan-out`, `size`) plus largest files |
| `find <query>` | `cairn_find` | FTS5 symbol search ranked exact-first with `--lang` and `--kind` filters |
| `outline <file>` | `cairn_outline` | File symbol outline with IDs, kinds, line ranges, and signatures |
| `show <file:symbol>` | `cairn_show` | Exact source lines of a single symbol from disk (with optional `--context`) |
| `callers <symbol>` | `cairn_callers` | Incoming callers (plus Rust `include_*!`, Zig `@embedFile`, and C++/GLSL `#include` links for shader files) |
| `callees <symbol>` | `cairn_callees` | Outgoing calls, uniform reads, imports, and file includes |
| `impact <symbol>` | `cairn_impact` | Transitive blast radius of changing one symbol, grouped by file |
| `map` | `cairn_map` | Compact repository overview: active repo path (MCP), languages, top directories, and entry points |
| `mcp-config [--global]` | — | Print ready-to-paste `mcpServers` JSON (global multi-repo with `--global`, or pinned to one repo; does not create/open DB) |

*In global multi-repo mode (`cairn mcp` without `--repo`), every MCP tool also accepts an optional `repo` parameter (absolute path) and automatically tracks the client's workspace via MCP `roots/list`.*

### In Detail

- **Single fast Rust binary** — 8 bundled tree-sitter grammars (Rust, WGSL, GLSL, Python, C++, JavaScript, TypeScript/TSX, Zig), prebuilt binaries for Linux/macOS/Windows, no daemons, no LSP servers, no runtime required.
- **1-turn context & execution tracing (`explore`, `trace`)** — `explore` packs search + exact source + 1-hop graph under a strict line budget; `trace` finds the shortest call/include chains `A → … → B` across files and languages with inline call-site snippets.
- **Pre-commit diff blast radius (`impact --diff`)** — maps `git diff` (`--staged`, `--base main...HEAD`, untracked files) to modified and deleted/renamed symbols and lists every affected transitive caller.
- **Read-only dead-code & reachability tree-shaking (`dead`)** — detects unused callables, dead-code islands (`A ↔ B`), and unreferenced files in repo-wide orphan mode or entry-point reachability mode (`--from main`).
- **Cross-file & cross-language linking** — links Rust ↔ WGSL (`include_str!`, `include_bytes!`, `include!`, `concat!(...)`), Zig ↔ GLSL/WGSL (`@embedFile`, `@import`, `@cInclude`, file-module calls), GLSL `#include "..."`, JavaScript ↔ TypeScript/TSX (NodeNext `.js`→`.ts`, barrels, CommonJS/ESM, JSX), C++ `#include "..."`, and Rust `module::fn` / turbofish `f::<T>()` calls.
- **Incremental auto-refresh & dual CLI + multi-repo MCP interface** — checks `(mtime, size)` in a few milliseconds before every query; exposes 12 compact CLI commands and a multi-repo stdio JSON-RPC 2.0 MCP server with 12 tools (tracks active workspaces via `roots/list`, accepts optional per-call `repo`, and `cairn mcp-config --global` generates one config for all projects).

## Status (v0.9)

Supported languages:
- **Rust** (`.rs`) — structs, enums, traits, impls, functions, methods, consts, statics, modules, macros, type aliases, calls (with `Self::` rewriting, `f::<T>()` turbofish calls, and `module::fn()`, `crate::`, `super::`, `self::` paths), method calls linked through the type of the object (parameters, fields, returned types, aliases, `Option`/`Vec`/`Mutex`... contents, traits, `Deref`), `use` imports (`pub use` and `*` included, across the crates of a workspace), and `include_*!` links.
- **WGSL** (`.wgsl`) — shader stages (`@vertex`, `@fragment`, `@compute`), functions, structs, `@group/@binding` uniforms/textures, consts, aliases, user function calls (with intrinsic filtering), and uniform/binding reads.
- **GLSL** (`.glsl`, `.vert`, `.frag`, `.comp`, `.geom`, `.tesc`, `.tese`, `.vsh`, `.fsh`, `.gsh`, `.rgen`, `.rmiss`, `.rchit`, `.rahit`, `.rint`, `.rcall`) — `main()` shader stages, functions (including OpenGL ES `highp`/`mediump`/`lowp` qualifiers and user-defined shadows of built-ins like `inverse`/`round`), forward declarations, structs, `const`/`shared` globals, `#define` macros, `#include "..."`, standalone uniforms/samplers, `uniform struct` bindings, interface blocks (including field-level `ReadsUniform` attribution on unnamed blocks), and GLSL/Vulkan built-in filtering.
- **Python** (`.py`, `.pyi`) — classes, functions (including `async def` and decorators), methods (with `self.`/`cls.` rewriting to `Class::method`), uppercase constants, docstrings, calls (with builtin filtering), and `import` statements.
- **C++** (`.cpp`, `.cc`, `.cxx`, `.c++`, `.hpp`, `.hh`, `.hxx`, `.h++`, `.h`, `.ipp`, `.tpp`, `.inl`) — namespaces, classes, structs, unions, enums, templates, functions, methods (including out-of-line `Class::method` and header declarations), type aliases (`using` / `typedef`), `#define` constants/macros, calls (with `this->` rewriting and stdlib noise filtering), method calls linked through the type of the object (parameters, fields, returned types, aliases, namespaces, base classes, template arguments, contents of the standard containers and smart pointers), and `#include "..."` cross-file links.
- **JavaScript** (`.js`, `.mjs`, `.cjs`, `.jsx`) — functions, async/generator functions, arrow/function expressions, classes, methods, class arrow fields, uppercase/exported constants, CommonJS `exports.*` / `module.exports.*` and `require(...)`, ESM `import`/`export ... from`, dynamic `import(...)`, JSX component render edges, `this.` rewriting, global/prototype noise filtering, and method calls linked through the type of the object (imports, classes and their bases, returned values, object literals, callback parameters, JSDoc types, contents of arrays, maps, sets and promises), with the names given by `package.json` and `tsconfig.json` / `jsconfig.json`.
- **TypeScript / TSX** (`.ts`, `.mts`, `.cts`, `.tsx`, `.d.ts`) — everything from JavaScript plus interfaces, type aliases, enums, namespaces, overload/abstract/ambient declarations (`is_declaration`), method calls linked through the declared types (interfaces, generics and their constraints, aliases, `declare global`, parameters of the functions given as arguments), NodeNext `.js`→`.ts` remapping, extensionless & `index.*` barrel resolution, and JS↔TS cross-file call linking.
- **Zig** (`.zig`) — structs, unions, opaques, enums, error sets, consts, vars, functions, methods, `extern fn` declarations, generic type functions (`fn Box(comptime T: type) type { return struct { ... }; }`), `test` blocks, `@import` file-module alias calls (`chunk::flush`), `@embedFile` / `@cInclude` links, `@call(...)`, `self`/`Self`/`@This()` calls, method calls linked through the type of the object (parameters, fields, returned types, aliases, generic instances, `build.zig` modules), and `std`/`builtin` noise filtering.

Planned languages (pluggable via `LanguageExtractor` in `src/extract/mod.rs`):
- C, HTML/CSS, Assembly.

Known limitations:
- **Inherited methods**: `self.` calls (Python) are qualified to the enclosing class (`Sub::method`) without walking inheritance hierarchies, so `callers Base::method` will not include calls made on a subclass instance via `self.method()`.
- **C++ macros**: a class written behind an export macro (`class API Motion { ... }`) is not indexed as a class, so calls on its objects are marked `ambiguous`.
- TypeScript `export import x = require(...)` re-export syntax does not emit an include/import edge.
- **Multi-repo MCP mode**:
  - When the client reports several workspace folders, only the first valid one is used by default; pass `repo` to query the others.
  - Workspace folders must be reported as percent-encoded `file://` URIs. If a client sends a folder name containing `#`, `?`, or `%` as is, the folder is refused, or cut at the `#` or `?` (`/work/C# app` is read as `/work/C`, which is used if it exists). The `repo` parameter takes the plain path and is not affected.
- **Dead-code analysis scope**:
  - `cairn dead` cannot see callers located in non-UTF-8, HTML/template (e.g. `.html`/`.astro`/`.svelte`), `.gitignored`, or >16 MiB files.
  - In default orphan mode, functions called only by tests are treated as referenced and not flagged; pass `--from <entry>` to surface code unreachable from production entry points.

## Benchmarks

Single native release binary: **19.6 MB** *(18.7 MiB)* (8 bundled tree-sitter grammars: Rust, WGSL, GLSL, Python, C++, JavaScript, TypeScript/TSX, Zig — 12 MCP tools, no runtime, no background daemon).

Measured on Linux x86-64 (**v0.8.0** release build, median of 5 runs; index sizes in decimal MB; 293-file Python/Rust row originally measured on v0.3.0):

| Workload | Cold scan | Single-file edit (incremental) | Warm no-change check | Query (`find` / `callers` / `impact` / `explore`) | `trace` | `dead` | Index size |
|---|---:|---:|---:|---:|---:|---:|---:|
| **4,000 Rust files** *(43,989 symbols, 39,990 edges)* | **1,018 ms** | **17.9 ms** | **15.8 ms** | **2.0 – 2.4 ms** (`hotspots`: **87.0 ms**) | **125.2 ms** | **481.6 ms** | **16.3 MB** |
| **313 mixed files** *(232 Rust, 69 WGSL, 12 Python — 7,338 symbols, 38,177 edges)* | **1,043 ms** | **11.2 ms** | **6.4 ms** | **2.3 – 4.5 ms** (`hotspots`: **33.3 ms**) | **43.4 ms** | **763.6 ms** | **8.6 MB** |
| **50 mixed files** *(49 TypeScript, 1 JavaScript — 212 symbols, 1,303 edges)* | **37.1 ms** | **4.0 ms** | **3.3 ms** | **2.2 – 2.6 ms** (`hotspots`: **3.6 ms**) | **3.4 ms** | **23.3 ms** | **0.35 MB** |
| **293 mixed files** *(284 Python, 9 Rust — 4,079 symbols, 20,485 edges; v0.3.0)* | **539 ms** | **27.1 ms** *(3,231-line file)* | **6.2 ms** | **2.1 – 3.3 ms** (`hotspots`: **16.7 ms**) | — | — | **5.2 MB** |

> *On `cairn` itself (17 Rust files, 23,144 lines, 749 symbols, 6,227 edges): cold scan **158 ms**, `trace --snippets` **8.0 ms**, `impact --diff` **88.5 ms**, `dead --from main` **110 ms**.*

### Token Efficiency (Context Reduction)

Estimated token footprint (`chars / 4`) on real navigation, path-tracing, diff-review, and dead-code tasks, comparing **reading the involved source files in full** vs. **`cairn` queries** (`trace`, `impact --diff`, and `dead` measured on **v0.8.0**):

| Task | Involved files | Full-file read | With `cairn` | Reduction |
|---|---:|---:|---:|---:|
| Inspect a WGSL function + WGSL caller + Rust `include_str!` (`explore`) | 3 files (2,505 lines) | ~24,708 tok | **~286 tok** | **-98.8%** (86×) |
| Find + show + 2-hop blast radius of a Rust method (`find` + `show` + `impact`) | 12 files (13,672 lines) | ~144,024 tok | **~988 tok** | **-99.3%** (146×) |
| Outline a 3,231-line Python file + show 1 method (`outline` + `show`) | 1 file (3,231 lines) | ~37,303 tok | **~2,050 tok** | **-94.5%** (18×) |
| Locate & inspect 1 method + callers in a 3,231-line Python file (`explore`) | 1 file (3,231 lines) | ~37,303 tok | **~172 tok** | **-99.5%** (217×) |
| Inspect a Python method + 1-hop callers (`explore`) | 3 files (1,300 lines) | ~13,044 tok | **~488 tok** | **-96.3%** (27×) |
| Trace a 4–5 hop Rust call chain with snippets (`trace main extern_c_ranges --snippets`, 8.0 ms) | 3 files (6,493 lines) | ~56,530 tok | **~604 tok** | **-98.9%** (94×) |
| Trace Rust → 3 WGSL shader modules (`trace gpu.rs:new painted_incidence --snippets`, 40.1 ms) | 4 files (4,480 lines) | ~48,806 tok | **~417 tok** | **-99.1%** (117×) |
| Blast radius of a 2-function Rust edit (`impact --diff`, default `--limit 60`, 88.5 ms) | 8 files (12,714 lines) | ~114,491 tok | **~1,052 tok** | **-99.1%** (109×) |
| Reachability audit on `cairn` (`dead --from src/main.rs:main`, 110 ms) | 17 files (23,144 lines) | ~207,598 tok | **~166 tok** | **-99.9%** (1,254×) |
| Repo-wide orphan scan on mixed Rust/WGSL/Python repo (`dead --limit 20`, 781 ms) | 313 files (137,021 lines) | ~1,366,314 tok | **~114 tok** | **-99.99%** (12,012×) |

> *Note: baselines compare against reading the involved files in full. Compared to agents using `grep` plus targeted line-range reads, net savings are smaller because `grep` already avoids full-file reads, while `explore`, `trace`, `impact --diff`, and `dead` still cut round-trips by collapsing search, source slicing, and cross-file call-graph analysis into a single call.*

## Install

### 1. Prebuilt binaries (GitHub Releases)

Download prebuilt archives from [GitHub Releases](https://github.com/fr4gments/cairn/releases/latest):
- **Linux**: `.tar.gz` for `x86_64` and `aarch64` — `-gnu` builds are fastest (require glibc ≥ 2.39, e.g. Ubuntu 24.04+); static `-musl` builds run on any Linux distribution (Debian 11/12, Ubuntu 20.04/22.04, Alpine) with ~60% slower cold scans due to musl's allocator.
- **macOS**: `.tar.gz` for `arm64` and `x86_64`
- **Windows**: `.zip` for `x86_64`
- **Checksums**: verify downloads against `SHA256SUMS.txt` attached to each release.

Example (Linux/macOS, `v0.9.7`):

```bash
TAG="v0.9.7"
TARGET="x86_64-unknown-linux-musl" # or x86_64-unknown-linux-gnu, aarch64-unknown-linux-musl, aarch64-apple-darwin, x86_64-apple-darwin
curl -fsSLO "https://github.com/fr4gments/cairn/releases/download/${TAG}/cairn-${TAG}-${TARGET}.tar.gz"
curl -fsSLO "https://github.com/fr4gments/cairn/releases/download/${TAG}/SHA256SUMS.txt"
# On macOS, replace sha256sum with: shasum -a 256 -c --ignore-missing SHA256SUMS.txt
sha256sum -c --ignore-missing SHA256SUMS.txt && \
  tar -xzf "cairn-${TAG}-${TARGET}.tar.gz" --strip-components=1 -C ~/.local/bin "cairn-${TAG}-${TARGET}/cairn"
```

### 2. Cargo from Git

```bash
cargo install --git https://github.com/fr4gments/cairn --locked
```

### 3. Build from source

```bash
cargo build --release --locked
cp target/release/cairn ~/.local/bin/cairn
```

> The index is stored outside the repository in `$XDG_CACHE_HOME/cairn/<hash>.db` (fallback `~/.cache/cairn/<hash>.db` on Unix or `%LOCALAPPDATA%\cairn\<hash>.db` on Windows, mode `0600`), so no `.gitignore` changes are needed and untrusted cloned repositories cannot plant or tamper with the database.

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

# Trace incoming callers (and Rust include_*!, Zig @embedFile, or C++/GLSL #include links for shader files)
cairn --repo /path/to/repo callers mineral_air

# Trace outgoing calls/references
cairn --repo /path/to/repo callees cliff

# Trace shortest call/include path(s) between two symbols or files
cairn --repo /path/to/repo trace main painted_incidence
cairn --repo /path/to/repo trace main painted_incidence --snippets
cairn --repo /path/to/repo trace main painted_incidence --max-paths 3 --exact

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

## Tracing Execution Paths

`cairn trace <from> <to>` finds the shortest call/include chains across files and languages (here a 7-hop exact trace from Rust → `include_str!("vol.wgsl")` → 3 WGSL shader modules):

```text
Trace from src/gpu.rs:new to painted_incidence (found 1 path(s), max_depth=8):
Path 1 (7 hops, exact):
  #39530 | method | src/gpu.rs:L213 | Renderer::new
    --[includes_file, L246, exact]-->
      | include_str!("vol.wgsl"),
  file   | src/vol.wgsl
    --[shader_entry, L668, exact]-->
      | @fragment fn land_fs(s:GroundPoint)->@location(0) vec4f {
  #34755 | shader | src/vol.wgsl:L668 | land_fs
    --[calls, L690, exact]-->
      | var base=cliff(s.point,normal,s.column,s.sediment,pixel,footprint);
  #34747 | fn     | src/vol.wgsl:L489 | cliff
    --[calls, L610, exact]-->
      | return material5(point,resolved,resolved,albedo,0.,loose,0.,finish,...);
  #34734 | fn     | src/vol.wgsl:L278 | material5
    --[calls, L360, exact]-->
      | return shade_exterior(field,local,lit_normal,v,tangent(normalize(position)),surface,
  #34979 | fn     | shaders/surface_light.wgsl:L129 | shade_exterior
    --[calls, L137, exact]-->
      | let response=surface_response(field,n,v,vertical,surface,incident,...);
  #34977 | fn     | shaders/surface_light.wgsl:L94 | surface_response
    --[calls, L109, exact]-->
      | let incidence = painted_incidence(painted_slope(dot(n,sun),sun.y,surface.sand),spread);
  #32166 | fn     | shaders/peint.wgsl:L299 | painted_incidence
```

Endpoints can be functions, methods, `#id`, `file:symbol`, files, containers (`trace Database escape_like`), or Rust modules (`trace db escape_like`). Pass `--exact` to skip dynamic trait/prototype dispatch and ambiguous homonym fallback, `--max-paths` for multiple alternatives, and `--snippets` to inline each calling line.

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

## Detecting Dead Code & Tree-Shaking

`cairn dead` (alias `unused`) is strictly **read-only** and runs in two modes:

1. **Orphan mode** (default) — flags unreachable private/internal functions, mutually recursive dead islands, and unreferenced files while keeping public/exported APIs, framework routes, trait/override impls, FFI/attribute hooks, and callbacks safe.
2. **Reachability mode** (`--from <entry>`, repeatable) — shakes everything unreachable from your production entry points, including test-only code.

```text
$ cairn --repo . dead --from src/main.rs:main
Dead code (reachability from main):
  #4249 | medium | method | src/db.rs:L613-L629 (17L) | Database::replace_file_data [exported]
  #4269 | medium | method | src/db.rs:L1044-L1060 (17L) | Database::outgoing_includes_for_file [exported]
  #4250 | medium | method | src/db.rs:L631-L639 (9L) | Database::remove_file [exported]
  #4251 | medium | method | src/db.rs:L641-L649 (9L) | Database::resolve_edges [exported]
  #4247 | medium | method | src/db.rs:L456-L463 (8L) | Database::set_meta [exported]
  #4241 | medium | method | src/db.rs:L234-L240 (7L) | Database::open_in_memory [exported]

Summary: 6 unused symbol(s) (0 high, 6 medium), 0 unreachable file(s)
```

In orphan mode, `high` marks unreferenced non-exported callables (with `[island: N syms]` for dead cycles), `medium` marks unused exported symbols (shown with `--include-exported` or in `--from` mode), and `--lang` filters results by language.

## Automatic Index Updates

The index updates **automatically on every query** (both CLI commands and MCP tool calls) — it does **not** depend on Git commits or manual rescans.

Before executing a query, `cairn` compares each file's `(mtime, size)` against its SQLite cache in a few milliseconds and only re-indexes added, modified, or deleted files. Each scan runs inside a single atomic `IMMEDIATE` transaction with **incremental edge resolution** — editing a file only re-resolves outgoing edges from changed files and incoming edges matching changed/added/removed symbols (falling back to full resolution only for cold scans or bulk changes affecting ≥25% of the repo).

- `cairn scan --force` — rebuild the entire index from scratch.
- `--no-refresh` — skip the automatic check for a query.

### Global flags
- `--repo <PATH>` — repository root (default: `.` for CLI commands; omit with `mcp` for multi-repo mode)
- `--db <PATH>` — custom SQLite path (default: `$XDG_CACHE_HOME/cairn/<hash>.db`)
- `--no-refresh` — skip incremental refresh before queries

## MCP Server Setup

Run `cairn` as a stdio MCP server exposing 12 tools (`cairn_map`, `cairn_outline`, `cairn_find`, `cairn_show`, `cairn_callers`, `cairn_callees`, `cairn_impact`, `cairn_diff_impact`, `cairn_hotspots`, `cairn_explore`, `cairn_dead`, `cairn_trace`).

### Global multi-repo mode (recommended)

Start `cairn mcp` **without `--repo`** so one global MCP entry works across every project on your machine:
- Automatically tracks the client's active workspace via MCP **`roots/list`** and `notifications/roots/list_changed` (falling back to the process working directory when it holds `.git` or a project file such as `Cargo.toml`, `package.json`, `pyproject.toml`, `build.zig`, or `CMakeLists.txt`).
- Never guesses: when the workspace folder is invalid, was deleted, or has not been reported yet, tools return an error asking for `repo` instead of answering about another project.
- Every MCP tool accepts an optional **`repo`** parameter (absolute path) to target any repository on demand, backed by a bounded LRU cache of SQLite connections.
- Refuses to index [broad/system directories](#refused-directories), so a global server launched from `$HOME` never scans your home directory.

Generate a ready-to-paste global `mcpServers` JSON snippet (does not create or open any database):

```bash
cairn mcp-config --global
```

```json
{
  "mcpServers": {
    "cairn": {
      "command": "/home/you/.local/bin/cairn",
      "args": ["mcp"]
    }
  }
}
```

For TOML-based MCP clients (e.g. `~/.codex/config.toml`), omit `--repo` as well:

```toml
[mcp_servers.cairn]
command = "/home/you/.local/bin/cairn"
args = ["mcp"]
```

#### Refused directories

In multi-repo mode, these directories are refused wherever they come from (client workspace, `repo` parameter, or working directory):

- **The directory itself, but not the projects inside it**: the filesystem root, your home directory, the temporary directory, `/home`, `/root`, `/usr`, `/var`, `/opt`, `/run`, `/mnt`, `/media`, and their macOS counterparts (`/Users`, `/Volumes`, `/Library`, `/Applications`...).
- **The directory and everything below it**: `/etc`, `/proc`, `/sys`, `/dev`, `/boot`, and on Windows `%WINDIR%`, `%ProgramFiles%`, and `%ProgramData%`.

The working directory must also hold `.git` or a project file, since it may be any folder the client was started from. A subfolder such as `my-project/src` does not qualify: pass `repo` with the project root.

Any other large folder (e.g. `~/Documents`) is accepted, and indexed in full, when you open it as your workspace or name it in `repo`. Pinned mode has no refused directories: `--repo` is always your own choice.

### Pinned single-repository mode

Pass `--repo` (or omit `--global` in `mcp-config`) to lock the MCP server to one repository — tool calls attempting to switch to another `repo` are rejected:

```bash
cairn --repo /path/to/your/repo mcp-config
cairn --repo /path/to/your/repo mcp-config --name cairn-myproject --bin /path/to/cairn
```

```json
{
  "mcpServers": {
    "cairn": {
      "command": "/home/you/.local/bin/cairn",
      "args": ["--repo", "/path/to/your/repo", "mcp"]
    }
  }
}
```

## Prompt Snippet for AI Agents (`AGENTS.md` / `CLAUDE.md`)

```text
Code navigation: `cairn` is installed globally with a SQLite index stored outside the repo that refreshes automatically on every query (no manual scan needed).
Before reading large `.rs`, `.wgsl`, `.glsl`/`.vert`/`.frag`/`.comp`, `.py`, `.cpp`/`.hpp`, `.js`/`.jsx`, `.ts`/`.tsx`, or `.zig` files, locate symbols and dependencies with:
- `cairn explore "<query>"` (single-shot context pack: search + exact source + 1-hop callers/callees/includes, strictly line-budgeted)
- `cairn find <query>` / `cairn outline <file>`
- `cairn show <file:symbol>` (reads only the symbol's exact lines; prefer `file:symbol` over `#id`)
- `cairn callers <symbol>` / `cairn callees <symbol>` / `cairn impact <symbol>`
- `cairn trace <from> <to> [--snippets] [--exact]` (shortest call/include path(s) between two symbols or files)
- `cairn impact --diff [--staged | --base <ref>]` (aggregated blast radius of modified symbols from `git diff`)
- `cairn hotspots [--by score|fan-in|fan-out|size]` (coupling and size radar)
- `cairn dead [--include-exported | --from <entry>]` (unused symbols, dead-code islands, unreferenced files)
When using the global multi-repo MCP server (`cairn_*` tools), check `cairn_map` to verify the active repo or pass `repo: "/abs/path/to/repo"` to target another repository.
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
- `src/extract/` — pluggable tree-sitter extractors (`rust.rs`, `wgsl.rs`, `glsl.rs`, `python.rs`, `cpp.rs`, `js.rs`, `zig.rs`).
- `src/db.rs` — SQLite schema (`meta`, `files`, `symbols`, `edges`, `symbols_fts` FTS5) + cross-file edge resolver.
- `src/scanner.rs` — `.gitignore`-aware incremental scanner (`ignore` crate).
- `src/git.rs` — hardened `git diff` runner and unified-diff hunk parser.
- `src/dead.rs` — unused symbol, dead-code island, and unreferenced file detector (orphan and `--from` reachability modes).
- `src/trace.rs` — shortest call/include path finder between two symbols or files.
- `src/query.rs` — target resolver and compact plain-text formatters.
- `src/mcp.rs` — newline-delimited JSON-RPC 2.0 MCP server over stdio (global multi-repo mode via `roots/list`, per-call `repo`, and bounded SQLite pool, or single-repo pinned mode).
- `src/mcp_config.rs` — ready-to-paste `mcpServers` JSON configuration generator (per-repo pinned or `--global` multi-repo).
- `src/main.rs` — `clap` CLI entrypoint.

## License

MIT + No Capture License (MITNC-1.1) (`LicenseRef-MITNC-1.1`) — see [LICENSE](LICENSE).
