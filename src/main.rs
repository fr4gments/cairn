use std::path::PathBuf;

use anyhow::{Result, bail};
use clap::{Parser, Subcommand};

use cairn::db::{Database, default_db_path};
use cairn::git::DiffScope;
use cairn::mcp;
use cairn::mcp_config::{McpConfigOptions, render_mcp_config};
use cairn::model::{HotspotSort, Language, SymbolKind};
use cairn::query;
use cairn::scanner;
use cairn::trace::TraceOptions;

#[derive(Parser)]
#[command(name = "cairn", version, about = "Lightweight SQLite code-graph and symbol index")]
struct Cli {
    /// Repository root directory (defaults to '.' for CLI commands; omit with `mcp` for multi-repo mode)
    #[arg(long, global = true)]
    repo: Option<PathBuf>,

    /// Path to SQLite index DB (defaults to $XDG_CACHE_HOME/cairn/<hash>.db)
    #[arg(long, global = true)]
    db: Option<PathBuf>,

    /// Skip automatic incremental refresh before queries
    #[arg(long, global = true)]
    no_refresh: bool,

    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Scan repository and update the SQLite index
    Scan {
        /// Force reindexing all files regardless of mtime/size
        #[arg(long)]
        force: bool,
    },
    /// Show compact repository map
    Map {
        #[arg(long, default_value_t = 20)]
        limit: usize,
    },
    /// Show symbol outline for a file
    Outline {
        file: String,
    },
    /// Search symbols across the index
    Find {
        query: String,
        #[arg(long)]
        lang: Option<String>,
        #[arg(long)]
        kind: Option<String>,
        #[arg(long, default_value_t = 25)]
        limit: usize,
    },
    /// Show exact source lines for a symbol
    Show {
        target: String,
        #[arg(long, default_value_t = 0)]
        context: u32,
    },
    /// Show incoming callers of a symbol
    Callers {
        target: String,
        #[arg(long, default_value_t = 1)]
        depth: usize,
        #[arg(long, default_value_t = 40)]
        limit: usize,
    },
    /// Show outgoing callees of a symbol
    Callees {
        target: String,
        #[arg(long, default_value_t = 1)]
        depth: usize,
        #[arg(long, default_value_t = 40)]
        limit: usize,
    },
    /// Show transitive blast radius of changing a symbol or git diff
    Impact {
        /// Symbol target (#id, qualified name, name, or file:name); omit when using --diff
        #[arg(required_unless_present = "diff", conflicts_with = "diff")]
        target: Option<String>,
        /// Compute aggregated blast radius of modified symbols from git diff
        #[arg(long)]
        diff: bool,
        /// Base git ref to compare against (requires --diff)
        #[arg(long, requires = "diff")]
        base: Option<String>,
        /// Diff only staged changes (requires --diff)
        #[arg(long, requires = "diff", conflicts_with = "base")]
        staged: bool,
        #[arg(long, default_value_t = 3)]
        depth: usize,
        #[arg(long, default_value_t = 60)]
        limit: usize,
    },
    /// Show coupling and size hotspots (fan-in, fan-out, line count)
    Hotspots {
        #[arg(long)]
        lang: Option<String>,
        #[arg(long, default_value = "score")]
        by: String,
        #[arg(long, default_value_t = 15)]
        limit: usize,
    },
    /// Build a line-budgeted context pack (search + source + 1-hop graph)
    Explore {
        query: String,
        #[arg(long)]
        lang: Option<String>,
        #[arg(long, default_value_t = 3)]
        max_symbols: usize,
        #[arg(long, default_value_t = 140)]
        max_lines: usize,
    },
    /// Detect unused callable symbols, dead-code islands, and unreferenced files
    #[command(visible_alias = "unused")]
    Dead {
        /// Entry symbol(s) or file(s) for reachability tree-shaking (repeatable: --from main)
        #[arg(long = "from")]
        from: Vec<String>,
        /// Filter output by language (rust, wgsl, glsl, python, cpp, js, ts, or zig)
        #[arg(long)]
        lang: Option<String>,
        /// Include public/exported symbols with 0 internal references
        #[arg(long)]
        include_exported: bool,
        #[arg(long, default_value_t = 40)]
        limit: usize,
    },
    /// Trace shortest call/include path(s) between two symbols or files
    #[command(visible_alias = "path")]
    Trace {
        /// Starting symbol (#id, qualified name, name, file:name, or file path)
        from: String,
        /// Target symbol (#id, qualified name, name, file:name, or file path)
        to: String,
        /// Maximum path length in hops (1..=15)
        #[arg(long = "max-depth", visible_alias = "depth", default_value_t = 8)]
        max_depth: usize,
        /// Maximum number of distinct paths to return (1..=10)
        #[arg(long = "max-paths", visible_alias = "limit", default_value_t = 3)]
        max_paths: usize,
        /// Include the calling source line snippet at each hop
        #[arg(long)]
        snippets: bool,
        /// Follow only exact/local edges (skip dynamic trait/prototype and ambiguous homonym fallback)
        #[arg(long)]
        exact: bool,
    },
    /// Run MCP JSON-RPC 2.0 server over stdio (multi-repo by default when --repo/--db are omitted)
    Mcp,
    /// Print ready-to-paste mcpServers JSON config (does not create/open DB)
    McpConfig {
        /// Server key name inside mcpServers JSON
        #[arg(long, default_value = "cairn")]
        name: String,
        /// Override cairn executable command/path in generated JSON
        #[arg(long)]
        bin: Option<String>,
        /// Generate a global multi-repo config (`args: ["mcp"]`) without pinning --repo
        #[arg(long)]
        global: bool,
    },
}

fn main() -> Result<()> {
    let cli = Cli::parse();
    if let Command::McpConfig {
        ref name,
        ref bin,
        global,
    } = cli.command
    {
        let opts = McpConfigOptions {
            repo: cli.repo.as_deref(),
            db: cli.db.as_deref(),
            no_refresh: cli.no_refresh,
            global,
            server_name: name,
            bin_override: bin.as_deref(),
        };
        println!("{}", render_mcp_config(&opts)?);
        return Ok(());
    }
    if matches!(cli.command, Command::Mcp) && cli.repo.is_none() && cli.db.is_none() {
        return mcp::run_mcp_server_multi_repo(!cli.no_refresh);
    }
    let repo_arg = cli.repo.unwrap_or_else(|| PathBuf::from("."));
    if !repo_arg.is_dir() {
        bail!(
            "repository path does not exist or is not a directory: {}",
            repo_arg.display()
        );
    }
    let repo_root = repo_arg.canonicalize()?;
    let db_path = match cli.db {
        Some(p) => p,
        None => default_db_path(&repo_root)?,
    };
    let mut db = Database::open(&db_path)?;

    match cli.command {
        Command::Scan { force } => {
            let report = scanner::scan_repo(&repo_root, &mut db, force)?;
            println!(
                "Scanned {} files ({} reindexed, {} removed) in {}ms | Total: {} files, {} symbols, {} edges",
                report.files_scanned,
                report.files_reindexed,
                report.files_removed,
                report.elapsed_ms,
                report.total_files,
                report.total_symbols,
                report.total_edges,
            );
        }
        Command::Map { limit } => {
            maybe_refresh(&repo_root, &mut db, !cli.no_refresh)?;
            println!("{}", query::cmd_map(&db, limit)?);
        }
        Command::Outline { file } => {
            maybe_refresh(&repo_root, &mut db, !cli.no_refresh)?;
            println!("{}", query::cmd_outline(&db, &file)?);
        }
        Command::Find {
            query: q,
            lang,
            kind,
            limit,
        } => {
            maybe_refresh(&repo_root, &mut db, !cli.no_refresh)?;
            let lang_filter = match lang {
                Some(ref s) => Some(Language::from_str_loose(s).ok_or_else(|| {
                    anyhow::anyhow!("unknown language '{s}' (expected rust, wgsl, glsl, python, cpp, js, ts, or zig)")
                })?),
                None => None,
            };
            let kind_filter = match kind {
                Some(ref s) => Some(SymbolKind::from_str_loose(s).ok_or_else(|| {
                    anyhow::anyhow!(
                        "unknown kind '{s}' (expected fn, method, shader, struct, class, interface, enum, trait, impl, type, const, static, binding, mod, or macro)"
                    )
                })?),
                None => None,
            };
            println!("{}", query::cmd_find(&db, &q, lang_filter, kind_filter, limit)?);
        }
        Command::Show { target, context } => {
            maybe_refresh(&repo_root, &mut db, !cli.no_refresh)?;
            println!("{}", query::cmd_show(&db, &repo_root, &target, context)?);
        }
        Command::Callers {
            target,
            depth,
            limit,
        } => {
            maybe_refresh(&repo_root, &mut db, !cli.no_refresh)?;
            println!("{}", query::cmd_callers(&db, &target, depth, limit)?);
        }
        Command::Callees {
            target,
            depth,
            limit,
        } => {
            maybe_refresh(&repo_root, &mut db, !cli.no_refresh)?;
            println!("{}", query::cmd_callees(&db, &target, depth, limit)?);
        }
        Command::Impact {
            target,
            diff,
            base,
            staged,
            depth,
            limit,
        } => {
            maybe_refresh(&repo_root, &mut db, !cli.no_refresh)?;
            if diff {
                let scope = if staged {
                    DiffScope::Staged
                } else if let Some(b) = base {
                    DiffScope::Base(b)
                } else {
                    DiffScope::WorkingTree
                };
                println!(
                    "{}",
                    query::cmd_diff_impact(&db, &repo_root, &scope, depth, limit)?
                );
            } else {
                println!(
                    "{}",
                    query::cmd_impact(&db, target.as_deref().unwrap(), depth, limit)?
                );
            }
        }
        Command::Hotspots { lang, by, limit } => {
            maybe_refresh(&repo_root, &mut db, !cli.no_refresh)?;
            let lang_filter = match lang {
                Some(ref s) => Some(Language::from_str_loose(s).ok_or_else(|| {
                    anyhow::anyhow!("unknown language '{s}' (expected rust, wgsl, glsl, python, cpp, js, ts, or zig)")
                })?),
                None => None,
            };
            let sort_by = HotspotSort::from_str_loose(&by).ok_or_else(|| {
                anyhow::anyhow!(
                    "unknown sort key '{by}' (expected score, fan-in, fan-out, or size)"
                )
            })?;
            println!("{}", query::cmd_hotspots(&db, lang_filter, sort_by, limit)?);
        }
        Command::Explore {
            query: q,
            lang,
            max_symbols,
            max_lines,
        } => {
            maybe_refresh(&repo_root, &mut db, !cli.no_refresh)?;
            let lang_filter = match lang {
                Some(ref s) => Some(Language::from_str_loose(s).ok_or_else(|| {
                    anyhow::anyhow!("unknown language '{s}' (expected rust, wgsl, glsl, python, cpp, js, ts, or zig)")
                })?),
                None => None,
            };
            println!(
                "{}",
                query::cmd_explore(&db, &repo_root, &q, lang_filter, max_symbols, max_lines)?
            );
        }
        Command::Dead {
            from,
            lang,
            include_exported,
            limit,
        } => {
            maybe_refresh(&repo_root, &mut db, !cli.no_refresh)?;
            let lang_filter = match lang {
                Some(ref s) => Some(Language::from_str_loose(s).ok_or_else(|| {
                    anyhow::anyhow!("unknown language '{s}' (expected rust, wgsl, glsl, python, cpp, js, ts, or zig)")
                })?),
                None => None,
            };
            println!(
                "{}",
                query::cmd_dead(&db, &repo_root, &from, lang_filter, include_exported, limit)?
            );
        }
        Command::Trace {
            from,
            to,
            max_depth,
            max_paths,
            snippets,
            exact,
        } => {
            maybe_refresh(&repo_root, &mut db, !cli.no_refresh)?;
            println!(
                "{}",
                query::cmd_trace(
                    &db,
                    &repo_root,
                    &from,
                    &to,
                    TraceOptions {
                        max_depth,
                        max_paths,
                        snippets,
                        exact_only: exact,
                    },
                )?
            );
        }
        Command::Mcp => {
            mcp::run_mcp_server(&repo_root, &mut db, !cli.no_refresh)?;
        }
        Command::McpConfig { .. } => unreachable!("handled before opening database"),
    }

    Ok(())
}

fn maybe_refresh(repo_root: &std::path::Path, db: &mut Database, refresh: bool) -> Result<()> {
    if refresh {
        scanner::scan_repo(repo_root, db, false)?;
    }
    Ok(())
}
