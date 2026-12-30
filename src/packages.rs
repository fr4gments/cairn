//! Packages of the repository, read from their manifests: an import of any other one leads
//! outside of the repository.

/// A package that other files import by name.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Package {
    pub language: String,
    /// Name used in imports.
    pub name: String,
    /// Root file, relative to the repository.
    pub path: String,
    /// Folder of the manifest, relative to the repository.
    pub dir: String,
}

/// Reads a `Cargo.toml` found in the folder `dir`. Only the few lines that name the crate matter,
/// so this is not a complete TOML parser.
pub fn read_cargo_manifest(dir: &str, text: &str) -> Vec<Package> {
    let in_dir = |path: &str| {
        if dir.is_empty() {
            path.to_string()
        } else {
            format!("{dir}/{path}")
        }
    };
    let mut section = String::new();
    let mut package_name = None;
    let mut lib_name = None;
    let mut lib_path = None;
    for line in text.lines() {
        let line = line.trim();
        if line.starts_with('[') {
            section = line.trim_matches(['[', ']', ' ']).to_string();
            continue;
        }
        let Some((key, value)) = line.split_once('=') else {
            continue;
        };
        let value = value.trim();
        let quoted = value
            .chars()
            .next()
            .filter(|q| matches!(q, '"' | '\''))
            .and_then(|q| value[1..].split(q).next());
        let Some(value) = quoted else { continue };
        match (section.as_str(), key.trim()) {
            ("package", "name") => package_name = Some(value.to_string()),
            ("lib", "name") => lib_name = Some(value.to_string()),
            ("lib", "path") => lib_path = Some(value.trim_start_matches("./").to_string()),
            _ => {}
        }
    }
    let Some(name) = lib_name.or(package_name) else {
        return Vec::new();
    };
    vec![Package {
        language: "rust".to_string(),
        name: name.replace('-', "_"),
        path: in_dir(lib_path.as_deref().unwrap_or("src/lib.rs")),
        dir: dir.to_string(),
    }]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cargo_manifests_give_the_name_used_in_imports() {
        let read = |text: &str| {
            read_cargo_manifest("crates/a", text)
                .into_iter()
                .map(|p| (p.name, p.path))
                .collect::<Vec<_>>()
        };
        let pair = |name: &str, path: &str| vec![(name.to_string(), path.to_string())];
        assert_eq!(
            read("[package]\nname = \"my-crate\" # comment\n[dependencies]\nname = \"no\"\n"),
            pair("my_crate", "crates/a/src/lib.rs")
        );
        assert_eq!(
            read("[lib]\nname = 'other'\npath = \"./lib/mod.rs\"\n[package]\nname = \"x\"\n"),
            pair("other", "crates/a/lib/mod.rs")
        );
        assert_eq!(read("[workspace]\nmembers = [\"a\"]\n"), []);
        assert_eq!(
            read("[package]\nname =\nname = \"\u{e9}"),
            pair("\u{e9}", "crates/a/src/lib.rs")
        );
    }
}
