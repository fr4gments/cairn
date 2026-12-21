pub mod cpp;
pub mod python;
pub mod rust;
pub mod wgsl;

use anyhow::Result;
use crate::model::{ExtractedFile, Language};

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
