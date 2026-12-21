use std::path::PathBuf;

use anyhow::{Result, bail};
use clap::{Parser, Subcommand};

use cairn::db::{Database, default_db_path};
use cairn::mcp;
use cairn::model::{Language, SymbolKind};
use cairn::query;
use cairn::scanner;

#[derive(Parser)]
#[command(name = "cairn", version, about = "Lightweight SQLite code-graph and symbol index")]
struct Cli {
    /// Repository root directory
    #[arg(long, global = true, default_value = ".")]
    repo: PathBuf,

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
    /// Show transitive blast radius of changing a symbol
    Impact {
        target: String,
        #[arg(long, default_value_t = 3)]
        depth: usize,
        #[arg(long, default_value_t = 60)]
        limit: usize,
    },
    /// Run MCP JSON-RPC 2.0 server over stdio
    Mcp,
}

fn main() -> Result<()> {
    let cli = Cli::parse();
    if !cli.repo.is_dir() {
        bail!(
            "repository path does not exist or is not a directory: {}",
            cli.repo.display()
        );
    }
    let repo_root = cli.repo.canonicalize()?;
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
                    anyhow::anyhow!("unknown language '{s}' (expected rust, wgsl, or python)")
                })?),
                None => None,
            };
            let kind_filter = match kind {
                Some(ref s) => Some(SymbolKind::from_str_loose(s).ok_or_else(|| {
                    anyhow::anyhow!(
                        "unknown kind '{s}' (expected fn, method, shader, struct, class, enum, trait, impl, type, const, static, binding, mod, or macro)"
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
            depth,
            limit,
        } => {
            maybe_refresh(&repo_root, &mut db, !cli.no_refresh)?;
            println!("{}", query::cmd_impact(&db, &target, depth, limit)?);
        }
        Command::Mcp => {
            mcp::run_mcp_server(&repo_root, &mut db, !cli.no_refresh)?;
        }
    }

    Ok(())
}

fn maybe_refresh(repo_root: &std::path::Path, db: &mut Database, refresh: bool) -> Result<()> {
    if refresh {
        scanner::scan_repo(repo_root, db, false)?;
    }
    Ok(())
}
