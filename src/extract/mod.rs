pub mod cpp;
pub mod python;
pub mod rust;
pub mod wgsl;

use std::time::{Duration, Instant};

use anyhow::{Result, bail};
use tree_sitter::{ParseOptions, Parser, Tree};

use crate::model::{ExtractedFile, Language};

/// Maximum character length preserved for extracted symbol names and scope strings.
pub const MAX_NAME_CHARS: usize = 256;

/// Maximum wall-clock time allowed for a single file's tree-sitter parse.
const PARSE_TIMEOUT: Duration = Duration::from_secs(2);

/// Char-safe truncation for extracted identifiers/scope names.
pub fn truncate_name(s: &str) -> String {
    match s.char_indices().nth(MAX_NAME_CHARS) {
        Some((byte_idx, _)) => s[..byte_idx].to_string(),
        None => s.to_string(),
    }
}

/// Parses `source` with a strict wall-clock timeout so pathological grammar inputs
/// abort cleanly instead of stalling scans or MCP calls.
pub fn parse_with_timeout(parser: &mut Parser, source: &str, lang_label: &str) -> Result<Tree> {
    let deadline = Instant::now() + PARSE_TIMEOUT;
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
        bail!("{lang_label} parse timed out after {}s", PARSE_TIMEOUT.as_secs());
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
        Language::Python => python::PythonExtractor.extract(source),
        Language::Cpp => cpp::CppExtractor.extract(source),
    }
}
