use anyhow::Result;
use crate::extract::LanguageExtractor;
use crate::model::{ExtractedFile, Language};

pub struct RustExtractor;

impl LanguageExtractor for RustExtractor {
    fn language(&self) -> Language {
        Language::Rust
    }

    fn extract(&self, _source: &str) -> Result<ExtractedFile> {
        Ok(ExtractedFile::default())
    }
}
