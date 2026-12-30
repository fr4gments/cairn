pub mod cpp;
pub(crate) mod cpp_scope;
pub mod glsl;
pub mod js;
mod js_doc;
mod js_scope;
pub mod python;
mod python_scope;
pub(crate) mod receiver;
pub mod rust;
mod rust_scope;
pub(crate) mod rust_std;
pub mod wgsl;
pub mod zig;
mod zig_scope;

use std::time::{Duration, Instant};

use anyhow::{Result, bail};
use tree_sitter::{ParseOptions, Parser, Tree};

use crate::model::{EdgeKind, ExtractedFile, Language};

/// Caller, kind, callee, line and receiver: what makes an edge unique in a file.
type EdgeKey = (Option<usize>, EdgeKind, String, u32, Option<String>);

/// Maximum character length preserved for extracted symbol names and scope strings.
pub const MAX_NAME_CHARS: usize = 256;

/// Base wall-clock parse timeout for small files, scaled up proportionally with file size.
const PARSE_TIMEOUT_BASE_MS: u64 = 2_000;
const PARSE_TIMEOUT_MAX_MS: u64 = 6_000;

fn parse_timeout_for_len(byte_len: usize) -> Duration {
    let ms = PARSE_TIMEOUT_BASE_MS
        .saturating_add((byte_len as u64) / 512)
        .clamp(PARSE_TIMEOUT_BASE_MS, PARSE_TIMEOUT_MAX_MS);
    Duration::from_millis(ms)
}

/// Char-safe tail-preserving truncation for extracted identifiers/scope names.
/// Keeping the trailing characters preserves method names inside deeply nested scopes.
pub fn truncate_name(s: &str) -> String {
    let count = s.chars().count();
    if count <= MAX_NAME_CHARS {
        return s.to_string();
    }
    let skip = count - (MAX_NAME_CHARS - 1);
    let byte_start = s
        .char_indices()
        .nth(skip)
        .map(|(idx, _)| idx)
        .unwrap_or(0);
    format!("…{}", &s[byte_start..])
}

/// Parses `source` with a size-proportional wall-clock timeout so pathological grammar inputs
/// abort cleanly instead of stalling scans or MCP calls.
pub fn parse_with_timeout(parser: &mut Parser, source: &str, lang_label: &str) -> Result<Tree> {
    let timeout = parse_timeout_for_len(source.len());
    let deadline = Instant::now() + timeout;
    let bytes = source.as_bytes();
    let mut timed_out = false;
    let mut callback = |byte_offset: usize, _position: tree_sitter::Point| -> &[u8] {
        if byte_offset >= bytes.len() {
            &[]
        } else {
            &bytes[byte_offset..]
        }
    };
    let mut progress = |_state: &tree_sitter::ParseState| -> bool {
        if Instant::now() >= deadline {
            timed_out = true;
            true
        } else {
            false
        }
    };
    let options = ParseOptions::new().progress_callback(&mut progress);
    let tree = parser.parse_with_options(&mut callback, None, Some(options));
    if timed_out {
        bail!(
            "{lang_label} parse timed out after {:.1}s",
            timeout.as_secs_f64()
        );
    }
    tree.ok_or_else(|| anyhow::anyhow!("failed to parse {lang_label} source"))
}

/// Pluggable language extractor interface.
/// Adding a new language (C, JS/TS, HTML, CSS, ASM...) only requires
/// implementing this trait and registering it in `extract_file`.
pub trait LanguageExtractor {
    fn language(&self) -> Language;
    fn extract(&self, source: &str) -> Result<ExtractedFile>;
}

pub fn extract_file(language: Language, source: &str) -> Result<ExtractedFile> {
    match language {
        Language::Rust => rust::RustExtractor.extract(source),
        Language::Wgsl => wgsl::WgslExtractor.extract(source),
        Language::Glsl => glsl::GlslExtractor.extract(source),
        Language::Python => python::PythonExtractor.extract(source),
        Language::Cpp => cpp::CppExtractor.extract(source),
        Language::JavaScript => js::JavaScriptExtractor.extract(source),
        Language::TypeScript => js::TypeScriptExtractor.extract(source),
        Language::Zig => zig::ZigExtractor.extract(source),
    }
}

pub fn extract_file_for_path(
    language: Language,
    path: &std::path::Path,
    source: &str,
) -> Result<ExtractedFile> {
    if language == Language::TypeScript
        && path
            .extension()
            .and_then(|e| e.to_str())
            .is_some_and(|e| e.eq_ignore_ascii_case("tsx"))
    {
        return js::TsxExtractor.extract(source);
    }
    extract_file(language, source)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn truncate_name_preserves_tail_and_utf8_boundaries() {
        let prefix = "é".repeat(400);
        let a = format!("{prefix}::method_alpha");
        let b = format!("{prefix}::method_beta");
        let ta = truncate_name(&a);
        let tb = truncate_name(&b);

        assert!(ta.starts_with('…'));
        assert!(ta.ends_with("::method_alpha"));
        assert!(tb.ends_with("::method_beta"));
        assert_ne!(ta, tb);
        assert_eq!(ta.chars().count(), MAX_NAME_CHARS);
        assert_eq!(tb.chars().count(), MAX_NAME_CHARS);
        assert_eq!(truncate_name("short::name"), "short::name");
    }

    #[test]
    fn parse_timeout_scales_with_file_size() {
        let small = parse_timeout_for_len(0);
        let mid = parse_timeout_for_len(512 * 1024);
        let large = parse_timeout_for_len(2 * 1024 * 1024);
        let huge = parse_timeout_for_len(100 * 1024 * 1024);

        assert_eq!(small, Duration::from_millis(2_000));
        assert!(mid > small);
        assert!(large > mid);
        assert_eq!(huge, Duration::from_millis(6_000));
    }
}
