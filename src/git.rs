use std::collections::BTreeSet;
use std::ffi::OsString;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc;
use std::time::{Duration, Instant};

use anyhow::{Context, Result, bail};

use crate::model::SUPPORTED_EXTENSIONS;
use crate::scanner::{MAX_FILE_BYTES, is_skipped_path};

/// Maximum git diff stdout captured (8 MiB).
const MAX_GIT_DIFF_BYTES: usize = 8 * 1024 * 1024;
/// Maximum git config stdout captured (512 KiB).
const MAX_GIT_CONFIG_BYTES: usize = 512 * 1024;
/// Maximum git stderr kept (16 KiB); anything beyond is read and discarded.
const MAX_GIT_STDERR_BYTES: usize = 16 * 1024;
/// Maximum number of distinct `filter.<name>` drivers neutralized before refusing to run git.
const MAX_GIT_FILTERS: usize = 256;
/// Hard wall-clock timeout for each git subprocess.
const GIT_TIMEOUT: Duration = Duration::from_secs(10);
/// How long to wait for EOF on git's pipes once git itself has exited.
const PIPE_GRACE: Duration = Duration::from_secs(1);
/// Maximum length for a user-supplied git revision/ref string.
const MAX_REF_LEN: usize = 256;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DiffScope {
    WorkingTree,
    Staged,
    Base(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiffFile {
    pub path: String,
    pub deleted: bool,
    pub untracked: bool,
    /// 1-based inclusive `(start_line, end_line)` changed/removed line ranges in the old file.
    pub old_hunks: Vec<(u32, u32)>,
    /// 1-based inclusive `(start_line, end_line)` changed line ranges in the new file
    /// (for pure deletions inside a surviving file, an anchor line `(line, line)` is stored).
    pub new_hunks: Vec<(u32, u32)>,
}

pub struct GitDiffResult {
    pub label: String,
    pub files: Vec<DiffFile>,
    pub old_rev: Option<String>,
    /// Present when the diff's new side is NOT the working tree on disk
    /// (e.g. `Some("")` for `--staged` index `:./path`, or `Some(rev)` for `A..B`/`A...B`).
    pub new_rev: Option<String>,
    /// True when the untracked file listing was too large and only its beginning was used.
    pub untracked_truncated: bool,
    pub ctx: GitContext,
}

/// Repository-specific settings applied to every hardened git invocation.
#[derive(Debug, Clone, Default)]
pub struct GitContext {
    /// `-c` arguments neutralizing every configured filter driver.
    filter_overrides: Vec<OsString>,
    /// Index inherited from a git hook, only when it belongs to this repository.
    index_file: Option<PathBuf>,
}

impl GitContext {
    fn discover(repo_root: &Path) -> Result<Self> {
        Ok(Self {
            filter_overrides: collect_filter_overrides(repo_root)?,
            index_file: std::env::var_os("GIT_INDEX_FILE")
                .and_then(|raw| own_index_file(repo_root, Path::new(&raw))),
        })
    }
}

struct GitOutput {
    exit_code: Option<i32>,
    stdout: Vec<u8>,
    stdout_truncated: bool,
    stderr: Vec<u8>,
}

/// Validates a user-supplied git revision/ref strictly to block option injection
/// (`--output=...`, `-c`, etc.) and shell/control/colon metacharacters.
pub fn validate_git_ref(r: &str) -> Result<()> {
    if r.is_empty() || r.trim().is_empty() {
        bail!("git ref must not be empty");
    }
    if r.len() > MAX_REF_LEN {
        bail!("git ref exceeds maximum length of {MAX_REF_LEN} bytes");
    }
    if r.starts_with('-') {
        bail!("invalid git ref '{r}': must not start with '-'");
    }
    if !r.chars().all(|c| {
        c.is_ascii_alphanumeric() || matches!(c, '.' | '_' | '/' | '-' | '~' | '^' | '#' | '@' | '+')
    }) {
        bail!("invalid git ref '{r}': contains disallowed characters");
    }
    Ok(())
}

#[cfg(unix)]
unsafe extern "C" {
    fn kill(pid: i32, sig: i32) -> i32;
}

/// Kills whatever is left of the dedicated process group led by `pid`.
fn kill_process_group(pid: u32) {
    #[cfg(unix)]
    if pid > 0 && pid <= i32::MAX as u32 {
        const SIGKILL: i32 = 9;
        // SAFETY: the child was spawned with `process_group(0)`, so `-pid` targets
        // only its dedicated process group and any child/grandchild processes it spawned.
        unsafe {
            kill(-(pid as i32), SIGKILL);
        }
    }
    #[cfg(not(unix))]
    let _ = pid;
}

fn kill_process_tree(child: &mut Child) {
    kill_process_group(child.id());
    let _ = child.kill();
    let _ = child.wait();
}

/// Builds hardened base git command configuration (disables hooks, fsmonitor, external diff,
/// sshCommand, bare repo fallback, index refresh, quotepath, and hostile git env vars).
fn build_hardened_git_cmd(repo_root: &Path, ctx: &GitContext, args: &[&str]) -> Command {
    let mut cmd = Command::new("git");
    cmd.arg("-C")
        .arg(repo_root)
        .arg("--no-pager")
        .args(["-c", "core.hooksPath=/dev/null"])
        .args(["-c", "diff.autoRefreshIndex=false"])
        .args(["-c", "safe.bareRepository=explicit"])
        .args(["-c", "core.sshCommand=false"])
        .args(["-c", "diff.external="])
        .args(["-c", "core.fsmonitor=false"])
        .args(["-c", "core.quotepath=false"])
        .args(["-c", "diff.noprefix=false"])
        .args(["-c", "diff.mnemonicPrefix=false"])
        .args(&ctx.filter_overrides)
        .args(args)
        .env("GIT_TERMINAL_PROMPT", "0")
        .env("GIT_NO_LAZY_FETCH", "1")
        .env_remove("GIT_DIFF_OPTS")
        .env_remove("GIT_DIR")
        .env_remove("GIT_WORK_TREE")
        .env_remove("GIT_INDEX_FILE")
        .env_remove("GIT_COMMON_DIR")
        .env_remove("GIT_EXTERNAL_DIFF")
        .env_remove("GIT_CONFIG_PARAMETERS")
        .env_remove("GIT_CONFIG_COUNT")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if let Some(index) = &ctx.index_file {
        cmd.env("GIT_INDEX_FILE", index);
    }

    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        cmd.process_group(0);
    }

    cmd
}

/// Reads at most `max` bytes. With `drain`, the rest is read and discarded so the writer never
/// gets SIGPIPE; otherwise `on_overflow` is raised and the pipe is closed right away.
fn read_capped(
    mut pipe: impl Read,
    max: usize,
    on_overflow: Option<&AtomicBool>,
) -> std::io::Result<(Vec<u8>, bool)> {
    let mut buf = Vec::new();
    (&mut pipe).take(max as u64 + 1).read_to_end(&mut buf)?;
    let truncated = buf.len() > max;
    if truncated {
        buf.truncate(max);
        match on_overflow {
            Some(flag) => flag.store(true, Ordering::Release),
            None => {
                std::io::copy(&mut pipe, &mut std::io::sink())?;
            }
        }
    }
    Ok((buf, truncated))
}

/// Runs `git` directly (no shell) with hardened config flags, bounded stdout/stderr
/// reader threads, process-group kill on timeout/truncation, and wall-clock timeout.
fn run_git_bounded_with_timeout(
    repo_root: &Path,
    ctx: &GitContext,
    args: &[&str],
    max_stdout_bytes: usize,
    timeout: Duration,
) -> Result<GitOutput> {
    let mut cmd = build_hardened_git_cmd(repo_root, ctx, args);
    let mut child = cmd
        .spawn()
        .with_context(|| "failed to execute git (is git installed?)")?;
    let pid = child.id();

    let stdout_pipe = child.stdout.take().expect("stdout piped");
    let stderr_pipe = child.stderr.take().expect("stderr piped");
    let exceeded = Arc::new(AtomicBool::new(false));

    // Detached threads reporting through channels: a process that escaped the group and still
    // holds a pipe can delay a reader forever, but never this function.
    let (out_tx, out_rx) = mpsc::channel();
    let (err_tx, err_rx) = mpsc::channel();
    let exceeded_flag = Arc::clone(&exceeded);
    std::thread::spawn(move || {
        let _ = out_tx.send(read_capped(stdout_pipe, max_stdout_bytes, Some(&exceeded_flag)));
    });
    std::thread::spawn(move || {
        let _ = err_tx.send(read_capped(stderr_pipe, MAX_GIT_STDERR_BYTES, None));
    });

    let deadline = Instant::now() + timeout;
    let status = loop {
        if exceeded.load(Ordering::Acquire) {
            kill_process_tree(&mut child);
            break None;
        }
        match child.try_wait() {
            Ok(Some(st)) => break Some(st),
            Ok(None) => {
                if Instant::now() >= deadline {
                    kill_process_tree(&mut child);
                    bail!("git command timed out after {:.1}s", timeout.as_secs_f64());
                }
                std::thread::sleep(Duration::from_millis(10));
            }
            Err(e) => {
                kill_process_tree(&mut child);
                return Err(e.into());
            }
        }
    };

    let (stdout, stdout_truncated) =
        recv_pipe(&out_rx, pid)?.context("failed to read git stdout")?;
    let (stderr, _) = recv_pipe(&err_rx, pid)?.context("failed to read git stderr")?;

    Ok(GitOutput {
        exit_code: status.and_then(|st| st.code()),
        stdout,
        stdout_truncated,
        stderr,
    })
}

/// Waits for a pipe reader once git has exited. If a background process still holds the pipe,
/// its process group is killed so the reader reaches EOF.
fn recv_pipe<T>(rx: &mpsc::Receiver<T>, pid: u32) -> Result<T> {
    if let Ok(v) = rx.recv_timeout(PIPE_GRACE) {
        return Ok(v);
    }
    kill_process_group(pid);
    rx.recv_timeout(PIPE_GRACE * 4)
        .map_err(|_| anyhow::anyhow!("git output pipe is still held open by a background process"))
}

fn run_git_bounded(
    repo_root: &Path,
    ctx: &GitContext,
    args: &[&str],
    max_stdout_bytes: usize,
) -> Result<GitOutput> {
    run_git_bounded_with_timeout(repo_root, ctx, args, max_stdout_bytes, GIT_TIMEOUT)
}

/// Resolves an inherited `GIT_INDEX_FILE` and accepts it only when it sits directly in this
/// repository's git directory. `git commit -a` and `git commit <path>` run `pre-commit` with a
/// temporary index there; an index belonging to another repository is ignored.
fn own_index_file(repo_root: &Path, raw: &Path) -> Option<PathBuf> {
    let out = run_git_bounded(
        repo_root,
        &GitContext::default(),
        &["rev-parse", "--absolute-git-dir", "--show-toplevel"],
        MAX_GIT_CONFIG_BYTES,
    )
    .ok()?;
    if out.exit_code != Some(0) {
        return None;
    }
    let text = String::from_utf8(out.stdout).ok()?;
    let (git_dir, top) = text.trim_end_matches(['\r', '\n']).split_once('\n')?;
    let git_dir = Path::new(git_dir.trim_end_matches('\r')).canonicalize().ok()?;

    // `join` keeps `raw` as is when it is absolute.
    let mut candidates = vec![Path::new(top).join(raw)];
    if let Ok(cwd) = std::env::current_dir() {
        candidates.push(cwd.join(raw));
    }
    candidates.into_iter().find_map(|cand| {
        let index = cand.canonicalize().ok()?;
        (index.is_file() && index.parent() == Some(git_dir.as_path())).then_some(index)
    })
}

#[cfg(unix)]
fn os_string_from_bytes(bytes: Vec<u8>) -> Option<OsString> {
    use std::os::unix::ffi::OsStringExt;
    Some(OsString::from_vec(bytes))
}

#[cfg(not(unix))]
fn os_string_from_bytes(bytes: Vec<u8>) -> Option<OsString> {
    String::from_utf8(bytes).ok().map(OsString::from)
}

/// Discovers all configured `filter.<name>.*` subsections and returns `-c` override args
/// neutralizing `clean`, `process`, `smudge`, and `required` for every one.
/// Fails closed: when the drivers cannot be listed or overridden exactly, git is not run.
fn collect_filter_overrides(repo_root: &Path) -> Result<Vec<OsString>> {
    let out = run_git_bounded(
        repo_root,
        &GitContext::default(),
        &["config", "--null", "--name-only", "--get-regexp", "^filter\\."],
        MAX_GIT_CONFIG_BYTES,
    )?;
    if out.stdout_truncated {
        bail!("refusing to run git: too many filter settings in the git configuration");
    }
    match out.exit_code {
        Some(0) => {}
        // `git config` exits with 1 when no key matches.
        Some(1) => return Ok(Vec::new()),
        _ => bail!("git config failed: {}", sanitize_stderr(&out.stderr)),
    }
    filter_overrides_from_keys(&out.stdout)
}

/// Builds the overrides from NUL-separated config keys. Names stay raw bytes, because a driver
/// name may be empty (`[filter ""]`) or not valid UTF-8 and git would still run it.
fn filter_overrides_from_keys(keys: &[u8]) -> Result<Vec<OsString>> {
    let mut names: BTreeSet<&[u8]> = BTreeSet::new();
    for key in keys.split(|&b| b == 0) {
        let Some(rest) = key.strip_prefix(b"filter.") else {
            continue;
        };
        // `filter.<attr>` without a subsection does not define a driver.
        let Some(dot) = rest.iter().rposition(|&b| b == b'.') else {
            continue;
        };
        let name = &rest[..dot];
        if name.iter().any(|b| matches!(b, b'=' | b'\n' | b'\r')) {
            bail!("refusing unsafe git filter name in repository config");
        }
        names.insert(name);
    }
    if names.len() > MAX_GIT_FILTERS {
        bail!(
            "refusing to run git: {} filter drivers configured (maximum {MAX_GIT_FILTERS})",
            names.len()
        );
    }

    let mut overrides = Vec::with_capacity(names.len() * 8);
    for name in names {
        for setting in ["clean=", "process=", "smudge=", "required=false"] {
            let mut arg = b"filter.".to_vec();
            arg.extend_from_slice(name);
            arg.push(b'.');
            arg.extend_from_slice(setting.as_bytes());
            let Some(arg) = os_string_from_bytes(arg) else {
                bail!("refusing unsafe git filter name in repository config");
            };
            overrides.push(OsString::from("-c"));
            overrides.push(arg);
        }
    }
    Ok(overrides)
}

fn supported_pathspecs() -> Vec<String> {
    SUPPORTED_EXTENSIONS
        .iter()
        .map(|ext| format!(":(icase)*.{ext}"))
        .collect()
}

fn sanitize_stderr(stderr: &[u8]) -> String {
    let raw = String::from_utf8_lossy(stderr);
    let trimmed = raw.trim();
    let mut out = String::new();
    for ch in trimmed.chars().take(300) {
        if ch == '\n' || ch == '\r' || ch == '\t' {
            out.push(' ');
        } else if ch.is_control() {
            continue;
        } else {
            out.push(ch);
        }
    }
    if out.is_empty() {
        "unknown git error".to_string()
    } else {
        out
    }
}

/// Reads a single file from a git revision (`""` reads from the git index `:./<path>`).
/// Returns `Ok(None)` if the file does not exist in that revision, exceeds `MAX_FILE_BYTES`,
/// or is not valid UTF-8.
pub fn read_git_file_at_rev(
    repo_root: &Path,
    ctx: &GitContext,
    rev: &str,
    rel_path: &str,
) -> Result<Option<String>> {
    if !rev.is_empty() {
        validate_git_ref(rev)?;
    }
    let clean = sanitize_diff_path(rel_path).unwrap_or_default();
    if clean.is_empty() {
        return Ok(None);
    }
    let spec = if rev.is_empty() {
        format!(":./{clean}")
    } else {
        format!("{rev}:./{clean}")
    };
    let out = run_git_bounded(
        repo_root,
        ctx,
        &["show", &spec],
        MAX_FILE_BYTES as usize,
    )?;
    if out.exit_code != Some(0) || out.stdout_truncated {
        return Ok(None);
    }
    Ok(String::from_utf8(out.stdout).ok())
}

/// Collects the unified diff (and untracked supported files for `WorkingTree`) relative to `repo_root`.
pub fn collect_git_diff(repo_root: &Path, scope: &DiffScope) -> Result<GitDiffResult> {
    let ctx = GitContext::discover(repo_root)?;
    let pathspecs = supported_pathspecs();

    let mut args: Vec<&str> = vec![
        "diff",
        "--relative",
        "--unified=0",
        "--inter-hunk-context=0",
        "--text",
        "--ignore-submodules=all",
        "--no-color",
        "--no-ext-diff",
        "--no-textconv",
        "--no-renames",
        "--src-prefix=a/",
        "--dst-prefix=b/",
    ];

    let (label, old_rev, new_rev, include_untracked) = match scope {
        DiffScope::Staged => {
            let head = run_git_bounded(
                repo_root,
                &ctx,
                &["rev-parse", "--verify", "--quiet", "HEAD"],
                MAX_GIT_CONFIG_BYTES,
            )?;
            let old = match head.exit_code {
                Some(0) => Some("HEAD".to_string()),
                Some(1) => None,
                _ => bail!("git rev-parse HEAD failed: {}", sanitize_stderr(&head.stderr)),
            };
            args.push("--cached");
            args.push("--");
            ("staged".to_string(), old, Some(String::new()), false)
        }
        DiffScope::Base(r) => {
            validate_git_ref(r)?;
            let (old, new) = if let Some((lhs, rhs)) = r.split_once("...") {
                let lhs_ref = if lhs.is_empty() { "HEAD" } else { lhs };
                let rhs_ref = if rhs.is_empty() { "HEAD" } else { rhs };
                validate_git_ref(lhs_ref)?;
                validate_git_ref(rhs_ref)?;
                let mb = run_git_bounded(
                    repo_root,
                    &ctx,
                    &["merge-base", lhs_ref, rhs_ref],
                    MAX_GIT_CONFIG_BYTES,
                )?;
                let old_sha = if mb.exit_code == Some(0) {
                    let s = String::from_utf8_lossy(&mb.stdout).trim().to_string();
                    if !s.is_empty() && validate_git_ref(&s).is_ok() {
                        Some(s)
                    } else {
                        Some(lhs_ref.to_string())
                    }
                } else {
                    Some(lhs_ref.to_string())
                };
                (old_sha, Some(rhs_ref.to_string()))
            } else if let Some((lhs, rhs)) = r.split_once("..") {
                let lhs_ref = if lhs.is_empty() { "HEAD" } else { lhs };
                let rhs_ref = if rhs.is_empty() { "HEAD" } else { rhs };
                validate_git_ref(lhs_ref)?;
                validate_git_ref(rhs_ref)?;
                (Some(lhs_ref.to_string()), Some(rhs_ref.to_string()))
            } else {
                (Some(r.clone()), None)
            };
            args.push(r.as_str());
            args.push("--");
            (format!("vs {r}"), old, new, false)
        }
        DiffScope::WorkingTree => {
            let head = run_git_bounded(
                repo_root,
                &ctx,
                &["rev-parse", "--verify", "--quiet", "HEAD"],
                MAX_GIT_CONFIG_BYTES,
            )?;
            match head.exit_code {
                Some(0) => {
                    args.push("HEAD");
                    args.push("--");
                    ("working tree vs HEAD".to_string(), Some("HEAD".to_string()), None, true)
                }
                Some(1) => {
                    args.push("--cached");
                    args.push("--");
                    ("staged (unborn HEAD)".to_string(), None, Some(String::new()), true)
                }
                _ => {
                    bail!("git rev-parse HEAD failed: {}", sanitize_stderr(&head.stderr));
                }
            }
        }
    };

    for ps in &pathspecs {
        args.push(ps.as_str());
    }

    let output = run_git_bounded(repo_root, &ctx, &args, MAX_GIT_DIFF_BYTES)?;
    if output.stdout_truncated {
        bail!(
            "git diff output exceeded {} MiB limit; narrow the diff range with --base or --staged",
            MAX_GIT_DIFF_BYTES / (1024 * 1024)
        );
    }
    if output.exit_code != Some(0) {
        bail!("git diff failed: {}", sanitize_stderr(&output.stderr));
    }

    let diff_text = String::from_utf8_lossy(&output.stdout);
    let mut files = parse_unified_diff(&diff_text);
    let mut untracked_truncated = false;

    if include_untracked {
        let mut seen: BTreeSet<String> = files.iter().map(|f| f.path.clone()).collect();
        let (paths, truncated) = list_untracked(repo_root, &ctx, &pathspecs, MAX_GIT_DIFF_BYTES)?;
        untracked_truncated = truncated;
        for path in paths {
            if seen.insert(path.clone()) {
                files.push(DiffFile {
                    path,
                    deleted: false,
                    untracked: true,
                    old_hunks: Vec::new(),
                    new_hunks: vec![(1, u32::MAX)],
                });
            }
        }
    }

    Ok(GitDiffResult {
        label,
        files,
        old_rev,
        new_rev,
        untracked_truncated,
        ctx,
    })
}

/// Lists untracked, non-ignored files that cairn would index. The flag is true when the listing
/// exceeded `max_bytes`, in which case only the paths received so far are returned.
fn list_untracked(
    repo_root: &Path,
    ctx: &GitContext,
    pathspecs: &[String],
    max_bytes: usize,
) -> Result<(Vec<String>, bool)> {
    let mut args: Vec<&str> = vec!["ls-files", "--others", "--exclude-standard", "-z", "--"];
    args.extend(pathspecs.iter().map(String::as_str));
    let out = run_git_bounded(repo_root, ctx, &args, max_bytes)?;
    if !out.stdout_truncated && out.exit_code != Some(0) {
        bail!("git ls-files failed: {}", sanitize_stderr(&out.stderr));
    }
    // Entries are NUL-terminated: whatever follows the last NUL is empty or cut short.
    let complete = out.stdout.iter().rposition(|&b| b == 0).unwrap_or(0);
    let paths = out.stdout[..complete]
        .split(|&b| b == 0)
        .filter_map(|entry| sanitize_diff_path(&String::from_utf8_lossy(entry)))
        .filter(|path| !is_skipped_path(repo_root, path))
        .collect();
    Ok((paths, out.stdout_truncated))
}

/// Stateful unified diff parser for `git diff --unified=0`.
/// Counts exact `old_rem`/`new_rem` lines per hunk so added/removed content lines
/// starting with `++ `, `-- `, `diff --git `, or `@@ ` can never spoof headers.
pub fn parse_unified_diff(diff_text: &str) -> Vec<DiffFile> {
    let mut files: Vec<DiffFile> = Vec::new();
    let mut old_path: Option<String> = None;
    let mut new_path: Option<String> = None;
    let mut deleted = false;
    let mut old_hunks: Vec<(u32, u32)> = Vec::new();
    let mut new_hunks: Vec<(u32, u32)> = Vec::new();
    let mut in_file = false;
    let mut in_header = false;
    let mut old_rem: u32 = 0;
    let mut new_rem: u32 = 0;

    let flush = |files: &mut Vec<DiffFile>,
                 in_file: &mut bool,
                 in_header: &mut bool,
                 old_path: &mut Option<String>,
                 new_path: &mut Option<String>,
                 deleted: &mut bool,
                 old_hunks: &mut Vec<(u32, u32)>,
                 new_hunks: &mut Vec<(u32, u32)>| {
        if !*in_file {
            return;
        }
        let chosen = if *deleted {
            old_path.take()
        } else {
            new_path.take().or_else(|| old_path.take())
        };
        if let Some(raw_path) = chosen
            && let Some(clean_path) = sanitize_diff_path(&raw_path)
        {
            let merged_old = merge_hunks(std::mem::take(old_hunks));
            let merged_new = merge_hunks(std::mem::take(new_hunks));
            if *deleted || !merged_old.is_empty() || !merged_new.is_empty() {
                files.push(DiffFile {
                    path: clean_path,
                    deleted: *deleted,
                    untracked: false,
                    old_hunks: merged_old,
                    new_hunks: merged_new,
                });
            }
        }
        *old_path = None;
        *new_path = None;
        *deleted = false;
        old_hunks.clear();
        new_hunks.clear();
        *in_file = false;
        *in_header = false;
    };

    for line in diff_text.lines() {
        if old_rem > 0 || new_rem > 0 {
            if line.starts_with('-') {
                old_rem = old_rem.saturating_sub(1);
            } else if line.starts_with('+') {
                new_rem = new_rem.saturating_sub(1);
            } else if line.starts_with(' ') {
                old_rem = old_rem.saturating_sub(1);
                new_rem = new_rem.saturating_sub(1);
            }
            // Lines starting with `\` (e.g. `\ No newline at end of file`) consume neither count.
            continue;
        }

        if line.starts_with("diff --git ") {
            flush(
                &mut files,
                &mut in_file,
                &mut in_header,
                &mut old_path,
                &mut new_path,
                &mut deleted,
                &mut old_hunks,
                &mut new_hunks,
            );
            in_file = true;
            in_header = true;
            continue;
        }
        if !in_file {
            continue;
        }
        if in_header {
            if let Some(rest) = line.strip_prefix("--- ") {
                old_path = parse_header_path(rest, "a/");
                continue;
            }
            if let Some(rest) = line.strip_prefix("+++ ") {
                new_path = parse_header_path(rest, "b/");
                deleted = new_path.is_none();
                continue;
            }
        }
        if let Some((os, oc, ns, nc)) = parse_hunk_header(line) {
            in_header = false;
            old_rem = oc;
            new_rem = nc;
            if oc > 0 {
                old_hunks.push((os, os.saturating_add(oc - 1)));
            }
            if nc > 0 {
                new_hunks.push((ns, ns.saturating_add(nc - 1)));
            } else if !deleted {
                let anchor = ns.max(1);
                new_hunks.push((anchor, anchor));
            }
        }
    }

    flush(
        &mut files,
        &mut in_file,
        &mut in_header,
        &mut old_path,
        &mut new_path,
        &mut deleted,
        &mut old_hunks,
        &mut new_hunks,
    );

    files
}

/// Path of a `---`/`+++` header without its `a/` or `b/` prefix, or `None` for `/dev/null`.
fn parse_header_path(rest: &str, prefix: &str) -> Option<String> {
    let rest = rest.trim_end_matches('\r');
    let path = match rest.strip_prefix('"') {
        Some(quoted) => unquote_c_style(quoted),
        // git appends a tab after unquoted names that contain spaces.
        None => rest.split('\t').next().unwrap_or(rest).to_string(),
    };
    if path == "/dev/null" {
        return None;
    }
    Some(path.strip_prefix(prefix).unwrap_or(&path).to_string())
}

/// Decodes git's C-style quoting (`\"`, `\\`, `\t`, `\303`...) up to the closing quote.
/// git quotes names holding `"`, `\` or control characters even with `core.quotepath=false`.
fn unquote_c_style(quoted: &str) -> String {
    let mut out: Vec<u8> = Vec::with_capacity(quoted.len());
    let mut bytes = quoted.bytes().peekable();
    while let Some(b) = bytes.next() {
        match b {
            b'"' => break,
            b'\\' => match bytes.next() {
                Some(b'a') => out.push(0x07),
                Some(b'b') => out.push(0x08),
                Some(b't') => out.push(b'\t'),
                Some(b'n') => out.push(b'\n'),
                Some(b'v') => out.push(0x0b),
                Some(b'f') => out.push(0x0c),
                Some(b'r') => out.push(b'\r'),
                Some(d @ b'0'..=b'7') => {
                    let mut val = u32::from(d - b'0');
                    for _ in 0..2 {
                        let Some(d @ b'0'..=b'7') = bytes.peek().copied() else {
                            break;
                        };
                        val = val * 8 + u32::from(d - b'0');
                        bytes.next();
                    }
                    out.push(val as u8);
                }
                Some(other) => out.push(other),
                None => break,
            },
            other => out.push(other),
        }
    }
    String::from_utf8_lossy(&out).into_owned()
}

/// git paths always use `/`; a backslash is a regular character of the file name.
fn sanitize_diff_path(raw: &str) -> Option<String> {
    if raw.is_empty() || raw.starts_with('/') {
        return None;
    }
    let mut parts = Vec::new();
    for seg in raw.split('/') {
        if seg.is_empty() || seg == "." {
            continue;
        }
        if seg == ".." {
            return None;
        }
        parts.push(seg);
    }
    if parts.is_empty() {
        None
    } else {
        Some(parts.join("/"))
    }
}

fn parse_hunk_part(tok: &str) -> Option<(u32, u32)> {
    let (start_s, count_s) = match tok.split_once(',') {
        Some((s, c)) => (s, Some(c)),
        None => (tok, None),
    };
    let start: u32 = start_s.parse().ok()?;
    let count: u32 = match count_s {
        Some(c) => c.parse().ok()?,
        None => 1,
    };
    Some((start, count))
}

fn parse_hunk_header(line: &str) -> Option<(u32, u32, u32, u32)> {
    let rest = line.strip_prefix("@@ ")?;
    let header_end = rest.find(" @@")?;
    let header = &rest[..header_end];
    let mut minus_part = None;
    let mut plus_part = None;
    for tok in header.split_whitespace() {
        if let Some(m) = tok.strip_prefix('-') {
            minus_part = Some(m);
        } else if let Some(p) = tok.strip_prefix('+') {
            plus_part = Some(p);
        }
    }
    let (os, oc) = parse_hunk_part(minus_part?)?;
    let (ns, nc) = parse_hunk_part(plus_part?)?;
    Some((os, oc, ns, nc))
}

fn merge_hunks(mut hunks: Vec<(u32, u32)>) -> Vec<(u32, u32)> {
    if hunks.len() <= 1 {
        return hunks;
    }
    hunks.sort_unstable();
    let mut merged: Vec<(u32, u32)> = Vec::with_capacity(hunks.len());
    for (s, e) in hunks {
        if let Some(last) = merged.last_mut()
            && s <= last.1.saturating_add(1)
        {
            last.1 = last.1.max(e);
        } else {
            merged.push((s, e));
        }
    }
    merged
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn validate_git_ref_rejects_flags_and_metacharacters() {
        let bad = [
            "",
            "   ",
            "-c",
            "--output=/tmp/pwn",
            "--ext-diff",
            "main;rm -rf /",
            "main$(id)",
            "HEAD:src/main.rs",
            "a b",
            "HEAD\0foo",
        ];
        for r in bad {
            assert!(validate_git_ref(r).is_err(), "expected error for ref {r:?}");
        }
        assert!(validate_git_ref(&"a".repeat(MAX_REF_LEN + 1)).is_err());

        let good = [
            "HEAD",
            "HEAD~1",
            "HEAD^2",
            "main",
            "origin/main",
            "v0.5.0",
            "feat/a-b_1",
            "main..HEAD",
            "main...HEAD",
            "fix/#123",
            "user@feat",
            "c++20",
        ];
        for r in good {
            assert!(validate_git_ref(r).is_ok(), "unexpected error for ref {r:?}");
        }
    }

    #[test]
    fn parse_unified_diff_handles_edits_deletions_spaces_and_deleted_files() {
        let diff = "\
diff --git a/src/my file.rs b/src/my file.rs
index 1111111..2222222 100644
--- a/src/my file.rs
+++ b/src/my file.rs
@@ -10,0 +11 @@ fn foo()
+    let x = 1;
@@ -20,3 +22,0 @@ fn bar()
-    old1();
-    old2();
-    old3();
@@ -30,2 +29,3 @@ fn baz()
-    o1();
-    o2();
+    a();
+    b();
+    c();
diff --git a/src/removed.ts b/src/removed.ts
deleted file mode 100644
index 3333333..0000000
--- a/src/removed.ts
+++ /dev/null
@@ -1,5 +0,0 @@
-export function gone() {}
-line2
-line3
-line4
-line5
diff --git a/../evil.rs b/../evil.rs
--- a/../evil.rs
+++ b/../evil.rs
@@ -1 +1 @@
-x
+y
";

        let files = parse_unified_diff(diff);
        assert_eq!(files.len(), 2);

        assert_eq!(files[0].path, "src/my file.rs");
        assert!(!files[0].deleted);
        assert_eq!(files[0].old_hunks, vec![(20, 22), (30, 31)]);
        assert_eq!(files[0].new_hunks, vec![(11, 11), (22, 22), (29, 31)]);

        assert_eq!(files[1].path, "src/removed.ts");
        assert!(files[1].deleted);
        assert_eq!(files[1].old_hunks, vec![(1, 5)]);
    }

    #[test]
    fn parse_unified_diff_blocks_spoofed_headers_and_deleted_body_dashes() {
        let diff = "\
diff --git a/evil.py b/evil.py
index 1111111..2222222 100644
--- a/evil.py
+++ b/evil.py
@@ -1,0 +2,2 @@
+++ b/src/safe.py
+diff --git a/fake.py b/fake.py
diff --git a/deleted.py b/deleted.py
deleted file mode 100644
index 3333333..0000000
--- a/deleted.py
+++ /dev/null
@@ -1,2 +0,0 @@
--- fake header line
-def gone(): pass
";
        let files = parse_unified_diff(diff);
        assert_eq!(files.len(), 2);
        assert_eq!(files[0].path, "evil.py");
        assert!(!files[0].deleted);
        assert_eq!(files[1].path, "deleted.py");
        assert!(files[1].deleted);
    }

    #[cfg(unix)]
    #[test]
    fn git_timeout_kills_grandchild_process_group_promptly() {
        let dir = std::env::temp_dir().join(format!("cairn-git-pgkill-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let start = Instant::now();
        let err = run_git_bounded_with_timeout(
            &dir,
            &GitContext {
                filter_overrides: vec![
                    "-c".into(),
                    "alias.hang=!sh -c 'sleep 10 & sleep 10'".into(),
                ],
                index_file: None,
            },
            &["hang"],
            1024,
            Duration::from_millis(250),
        )
        .err()
        .expect("expected timeout error");
        let elapsed = start.elapsed();

        assert!(err.to_string().contains("timed out"), "unexpected error: {err}");
        assert!(
            elapsed < Duration::from_secs(3),
            "process group kill hung too long: {elapsed:?}"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn git_filters_hooks_and_gitattributes_diff_disabled() {
        let dir = std::env::temp_dir().join(format!("cairn-git-harden-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("hooks")).unwrap();

        let run = |args: &[&str]| {
            let st = Command::new("git")
                .arg("-C")
                .arg(&dir)
                .args(args)
                .status()
                .unwrap();
            assert!(st.success(), "git {args:?} failed");
        };

        run(&["init"]);
        std::fs::write(dir.join(".gitattributes"), "*.py -diff filter=evil\n").unwrap();
        std::fs::write(dir.join("app.py"), "def hello():\n    return 1\n").unwrap();
        run(&["add", "."]);
        run(&[
            "-c",
            "user.name=test",
            "-c",
            "user.email=test@example.com",
            "commit",
            "-m",
            "init",
        ]);

        let filter_marker = dir.join("filter_ran");
        let hook_marker = dir.join("hook_ran");
        let hook_script = dir.join("hooks/post-index-change");
        std::fs::write(
            &hook_script,
            format!("#!/bin/sh\ntouch {}\n", hook_marker.display()),
        )
        .unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            std::fs::set_permissions(&hook_script, std::fs::Permissions::from_mode(0o755)).unwrap();
        }

        let clean_cmd = format!("touch {} && cat", filter_marker.display());
        run(&["config", "filter.evil.clean", &clean_cmd]);
        run(&["config", "filter.evil.smudge", &clean_cmd]);
        run(&["config", "filter.evil.required", "true"]);
        run(&["config", "core.hooksPath", &dir.join("hooks").to_string_lossy()]);

        std::fs::write(dir.join("app.py"), "def hello():\n    return 2\n").unwrap();

        let res = collect_git_diff(&dir, &DiffScope::WorkingTree).unwrap();
        assert!(!filter_marker.exists(), "git filter executed unexpectedly!");
        assert!(!hook_marker.exists(), "git hook executed unexpectedly!");
        assert!(
            res.files.iter().any(|f| f.path == "app.py"),
            "expected app.py change despite -diff attribute: {:?}",
            res.files
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    /// Fresh repository with one commit holding `app.py`.
    fn init_repo(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("cairn-git-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        git(&dir, &["init", "-q"]);
        std::fs::write(dir.join("app.py"), "def hello():\n    return 1\n").unwrap();
        git(&dir, &["add", "."]);
        git(
            &dir,
            &["-c", "user.name=t", "-c", "user.email=t@example.com", "commit", "-qm", "init"],
        );
        dir
    }

    fn git(dir: &Path, args: &[&str]) {
        let st = Command::new("git").arg("-C").arg(dir).args(args).status().unwrap();
        assert!(st.success(), "git {args:?} failed");
    }

    #[cfg(unix)]
    fn alias_ctx(alias: &str) -> GitContext {
        GitContext {
            filter_overrides: vec!["-c".into(), format!("alias.probe=!{alias}").into()],
            index_file: None,
        }
    }

    #[test]
    fn filter_overrides_cover_raw_names_and_fail_closed() {
        let keys = b"filter.lfs.clean\0filter..clean\0filter.a.b.process\0filter.lfs.required\0";
        let args = filter_overrides_from_keys(keys).unwrap();
        for expected in ["filter..clean=", "filter..process=", "filter.a.b.clean=", "filter.lfs.required=false"] {
            assert!(args.iter().any(|a| a == expected), "missing {expected}: {args:?}");
        }
        assert_eq!(args.len(), 3 * 8);

        assert!(filter_overrides_from_keys(b"filter.a=b.clean\0").is_err());
        let many: Vec<u8> = (0..=MAX_GIT_FILTERS)
            .flat_map(|i| format!("filter.f{i}.clean\0").into_bytes())
            .collect();
        assert!(filter_overrides_from_keys(&many).is_err());
    }

    #[cfg(unix)]
    #[test]
    fn oddly_named_filters_never_run() {
        for (tag, name) in [("empty", &b""[..]), ("latin1", &b"x\xff"[..])] {
            let dir = init_repo(&format!("filter-{tag}"));
            let marker = dir.join("filter_ran");
            let mut config = std::fs::read(dir.join(".git/config")).unwrap();
            config.extend_from_slice(b"[filter \"");
            config.extend_from_slice(name);
            config.extend_from_slice(
                format!("\"]\n\tclean = touch {} && cat\n", marker.display()).as_bytes(),
            );
            std::fs::write(dir.join(".git/config"), config).unwrap();
            std::fs::create_dir_all(dir.join(".git/info")).unwrap();
            let attributes = [&b"*.py filter="[..], name, b"\n"].concat();
            std::fs::write(dir.join(".git/info/attributes"), attributes).unwrap();
            std::fs::write(dir.join("app.py"), "def hello():\n    return 2\n").unwrap();

            let res = collect_git_diff(&dir, &DiffScope::WorkingTree).unwrap();
            assert!(!marker.exists(), "filter '{tag}' executed");
            assert_eq!(res.files.len(), 1);
            let _ = std::fs::remove_dir_all(&dir);
        }
    }

    #[test]
    fn oversized_filter_config_is_refused() {
        let dir = init_repo("filter-huge");
        let pad = "p".repeat(2000);
        let extra: String =
            (0..300).map(|i| format!("[filter \"{pad}{i}\"]\n\tclean = false\n")).collect();
        let mut config = std::fs::read_to_string(dir.join(".git/config")).unwrap();
        config.push_str(&extra);
        std::fs::write(dir.join(".git/config"), config).unwrap();

        let err = collect_git_diff(&dir, &DiffScope::WorkingTree).err().expect("must be refused");
        assert!(err.to_string().contains("too many filter settings"), "{err}");
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn large_stderr_is_drained_and_background_process_does_not_block() {
        let dir = init_repo("pipes");
        let run = |alias: &str| {
            let timeout = Duration::from_secs(20);
            run_git_bounded_with_timeout(&dir, &alias_ctx(alias), &["probe"], 1024, timeout).unwrap()
        };

        // Shell builtins only: some `head` implementations exit with 0 on a closed pipe.
        let line = "w".repeat(200);
        let noisy = run(&format!(
            "i=0; while [ $i -lt 2000 ]; do echo {line} >&2 || exit 3; i=$((i+1)); done; echo done"
        ));
        assert_eq!(noisy.exit_code, Some(0));
        assert_eq!(noisy.stdout, b"done\n");
        assert_eq!(noisy.stderr.len(), MAX_GIT_STDERR_BYTES);

        let start = Instant::now();
        let left_behind = run("sleep 15 & echo done");
        assert_eq!(left_behind.stdout, b"done\n");
        assert!(start.elapsed() < Duration::from_secs(8), "blocked {:?}", start.elapsed());
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn untracked_listing_reports_truncation() {
        let dir = init_repo("untracked");
        for name in ["one.py", "two.py", "three.py"] {
            std::fs::write(dir.join(name), "x = 1\n").unwrap();
        }
        let ctx = GitContext::default();
        let (all, truncated) = list_untracked(&dir, &ctx, &supported_pathspecs(), 1024).unwrap();
        assert_eq!((all.len(), truncated), (3, false));
        // "one.py\0three.py\0two.py\0" cut in the middle of the second name.
        let (some, truncated) = list_untracked(&dir, &ctx, &supported_pathspecs(), 10).unwrap();
        assert_eq!((some, truncated), (vec!["one.py".to_string()], true));
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn inherited_index_is_used_only_inside_this_repository() {
        let dir = init_repo("index-own");
        let other = init_repo("index-other");
        let git_dir = dir.join(".git").canonicalize().unwrap();
        std::fs::copy(git_dir.join("index"), git_dir.join("next-index-1.lock")).unwrap();

        let relative = own_index_file(&dir, Path::new(".git/next-index-1.lock"));
        assert_eq!(relative, Some(git_dir.join("next-index-1.lock")));
        let absolute = own_index_file(&dir, &dir.join(".git/index"));
        assert_eq!(absolute, Some(git_dir.join("index")));
        assert_eq!(own_index_file(&dir, &other.join(".git/index")), None);
        assert_eq!(own_index_file(&dir, Path::new(".git/absent")), None);
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&other);
    }

    #[test]
    fn quoted_header_paths_are_decoded() {
        assert_eq!(parse_header_path("\"b/we\\\"ird.py\"", "b/").unwrap(), "we\"ird.py");
        assert_eq!(parse_header_path("\"b/a\\\\b\\t\\303\\251.py\"\t", "b/").unwrap(), "a\\b\té.py");
        assert_eq!(parse_header_path("b/with space.py\t", "b/").unwrap(), "with space.py");
        assert_eq!(parse_header_path("/dev/null", "b/"), None);
        // A backslash belongs to the name: it must not point at another file.
        assert_eq!(sanitize_diff_path("src\\safe.py").unwrap(), "src\\safe.py");
    }
}
