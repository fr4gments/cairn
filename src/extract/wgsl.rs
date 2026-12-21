use anyhow::Result;
use crate::extract::LanguageExtractor;
use crate::model::{ExtractedFile, Language};

pub struct WgslExtractor;

impl LanguageExtractor for WgslExtractor {
    fn language(&self) -> Language {
        Language::Wgsl
    }

    fn extract(&self, _source: &str) -> Result<ExtractedFile> {
        Ok(ExtractedFile::default())
    }
}
