//! Packages of the repository, read from their manifests: an import of any other one leads
//! outside of the repository.

use std::collections::BTreeSet;

use serde_json::Value as Json;

use crate::db::resolve_relative_path_checked;

/// A package that other files import by name.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Package {
    pub language: String,
    /// Name used in imports.
    pub name: String,
    /// Root file, relative to the repository. For JavaScript: the places where it may be, with
    /// `|` between them; nothing for a package that is not in the repository; `=src/*` for another
    /// name that the files of `dir` give to `src/*`.
    pub path: String,
    /// Folder of the manifest, relative to the repository.
    pub dir: String,
}

pub fn is_manifest(file_name: &str) -> bool {
    let is_config = |name: &str| file_name.starts_with(name) && file_name.ends_with(".json");
    matches!(file_name, "Cargo.toml" | "package.json")
        || is_config("tsconfig")
        || is_config("jsconfig")
}

/// Reads a manifest found in the folder `dir`.
pub fn read_manifest(dir: &str, file_name: &str, text: &str) -> Vec<Package> {
    match file_name {
        "Cargo.toml" => read_cargo_manifest(dir, text),
        "package.json" => read_node_manifest(dir, text),
        _ => read_js_config(dir, text),
    }
}

/// Reads a `Cargo.toml` found in the folder `dir`. Only the few lines that name the crate matter,
/// so this is not a complete TOML parser.
fn read_cargo_manifest(dir: &str, text: &str) -> Vec<Package> {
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

fn js_package(name: &str, path: String, dir: &str) -> Package {
    Package {
        language: "javascript".to_string(),
        name: name.to_string(),
        path,
        dir: dir.to_string(),
    }
}

/// A path of a manifest, from the root of the repository.
fn path_in(dir: &str, path: &str) -> Option<String> {
    let manifest = if dir.is_empty() {
        "manifest".to_string()
    } else {
        format!("{dir}/manifest")
    };
    resolve_relative_path_checked(&manifest, path)
}

/// Every path in the conditions of an `exports` field.
fn exported_paths(value: &Json, found: &mut Vec<String>) {
    match value {
        Json::String(path) => found.push(path.clone()),
        Json::Object(conditions) => {
            for value in conditions.values() {
                exported_paths(value, found);
            }
        }
        _ => {}
    }
}

/// `package.json`: the package itself, what it calls by another name, and what it needs.
fn read_node_manifest(dir: &str, text: &str) -> Vec<Package> {
    let Ok(manifest) = serde_json::from_str::<Json>(text) else {
        return Vec::new();
    };
    let mut packages = Vec::new();
    for field in [
        "dependencies",
        "devDependencies",
        "peerDependencies",
        "optionalDependencies",
    ] {
        let names = manifest.get(field).and_then(Json::as_object);
        for name in names.into_iter().flat_map(|names| names.keys()) {
            packages.push(js_package(name, String::new(), ""));
        }
    }
    let paths_of = |value: &Json| {
        let mut paths = Vec::new();
        exported_paths(value, &mut paths);
        places(dir, paths.iter().map(String::as_str))
    };
    if let Some(names) = manifest.get("imports").and_then(Json::as_object) {
        for (name, value) in names {
            packages.push(js_package(name, format!("={}", paths_of(value)), dir));
        }
    }
    let Some(name) = manifest
        .get("name")
        .and_then(Json::as_str)
        .filter(|n| !n.is_empty())
    else {
        return packages;
    };
    let mut roots: Vec<String> = Vec::new();
    let exports = manifest.get("exports");
    let subpaths = exports
        .and_then(Json::as_object)
        .filter(|exports| exports.keys().any(|key| key.starts_with('.')));
    match subpaths {
        Some(subpaths) => {
            for (key, value) in subpaths {
                match key.strip_prefix("./") {
                    Some(inside) => {
                        let path = format!("={}", paths_of(value));
                        packages.push(js_package(&format!("{name}/{inside}"), path, ""));
                    }
                    None => exported_paths(value, &mut roots),
                }
            }
        }
        None => exported_paths(exports.unwrap_or(&Json::Null), &mut roots),
    }
    let fields = ["source", "module", "main", "types"];
    let named = fields
        .iter()
        .filter_map(|field| manifest.get(*field)?.as_str());
    roots.extend(named.map(str::to_string));
    roots.extend(["src/index", "index"].map(str::to_string));
    let path = places(dir, roots.iter().map(String::as_str));
    packages.push(js_package(name, path, dir));
    packages
}

/// Where a published file may come from: `dist/a.js`, then `src/a.js`.
fn places<'a>(dir: &str, paths: impl Iterator<Item = &'a str>) -> String {
    let mut found: Vec<String> = Vec::new();
    for path in paths {
        let path = path.trim_start_matches("./");
        let source = path
            .split_once('/')
            .filter(|(folder, _)| matches!(*folder, "dist" | "build" | "lib" | "out"))
            .map(|(_, rest)| format!("src/{rest}"));
        for path in [Some(path.to_string()), source].into_iter().flatten() {
            if let Some(path) =
                path_in(dir, &path).filter(|p| !p.contains('|') && !found.contains(p))
            {
                found.push(path);
            }
        }
    }
    found.join("|")
}

/// `tsconfig.json` or `jsconfig.json`: the names that it gives to folders.
fn read_js_config(dir: &str, text: &str) -> Vec<Package> {
    let Ok(config) = serde_json::from_str::<Json>(&without_comments(text)) else {
        return Vec::new();
    };
    let Some(options) = config.get("compilerOptions") else {
        return Vec::new();
    };
    let base = options.get("baseUrl").and_then(Json::as_str);
    let Some(root) = path_in(dir, base.unwrap_or(".")) else {
        return Vec::new();
    };
    let mut packages = Vec::new();
    let names = options.get("paths").and_then(Json::as_object);
    for (name, paths) in names.into_iter().flatten() {
        let paths = paths
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(Json::as_str);
        let paths: BTreeSet<String> = paths.filter_map(|path| path_in(&root, path)).collect();
        if !paths.is_empty() {
            let paths: Vec<String> = paths.into_iter().collect();
            packages.push(js_package(name, format!("={}", paths.join("|")), dir));
        }
    }
    if base.is_some()
        && let Some(path) = path_in(&root, "*")
    {
        packages.push(js_package("*", format!("={path}"), dir));
    }
    packages
}

/// These files may have comments, and commas before a closing bracket.
fn without_comments(text: &str) -> String {
    let mut kept = String::with_capacity(text.len());
    let mut chars = text.trim_start_matches('\u{feff}').chars().peekable();
    while let Some(c) = chars.next() {
        match (c, chars.peek()) {
            ('"', _) => {
                kept.push(c);
                while let Some(c) = chars.next() {
                    kept.push(c);
                    match c {
                        '"' => break,
                        '\\' => kept.extend(chars.next()),
                        _ => {}
                    }
                }
            }
            ('/', Some('/')) => while chars.next_if(|c| *c != '\n').is_some() {},
            ('/', Some('*')) => {
                let mut before = ' ';
                chars.next();
                for c in chars.by_ref() {
                    if (before, c) == ('*', '/') {
                        break;
                    }
                    before = c;
                }
            }
            (']' | '}', _) => {
                let end = kept.trim_end();
                if end.ends_with(',') {
                    kept.truncate(end.len() - 1);
                }
                kept.push(c);
            }
            _ => kept.push(c),
        }
    }
    kept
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

    fn names(packages: Vec<Package>) -> Vec<String> {
        packages
            .iter()
            .map(|p| format!("{} -> {} in {:?}", p.name, p.path, p.dir))
            .collect()
    }

    #[test]
    fn node_manifests_give_the_package_and_what_it_needs() {
        let text = r##"{
            "name": "@me/tool", "main": "./dist/main.js",
            "exports": { ".": { "import": "./dist/main.js" }, "./b": "./lib/b.js", "./c/*": "./c/*" },
            "imports": { "#util": "./src/util.js" },
            "dependencies": { "three": "^1" }, "devDependencies": { "vite": "*" }
        }"##;
        assert_eq!(
            names(read_manifest("packages/tool", "package.json", text)),
            [
                "three ->  in \"\"",
                "vite ->  in \"\"",
                "#util -> =packages/tool/src/util.js in \"packages/tool\"",
                "@me/tool/b -> =packages/tool/lib/b.js|packages/tool/src/b.js in \"\"",
                "@me/tool/c/* -> =packages/tool/c/* in \"\"",
                "@me/tool -> packages/tool/dist/main.js|packages/tool/src/main.js|\
                 packages/tool/src/index|packages/tool/index in \"packages/tool\"",
            ]
        );
        assert_eq!(
            names(read_manifest("", "package.json", "{ \"private\": true }")),
            [""; 0]
        );
        assert_eq!(names(read_manifest("", "package.json", "[1, ")), [""; 0]);
    }

    #[test]
    fn js_configs_give_other_names_to_folders() {
        let text = "\u{feff}{ // \"no\"
            \"compilerOptions\": { /* , */
                \"baseUrl\": \"./src\",
                \"paths\": { \"@/*\": [\"./*\",], \"up//\": [\"../../../x\"], \"c\": [\"../c.ts\"] },
            },
        }";
        assert_eq!(
            names(read_manifest("web", "tsconfig.app.json", text)),
            [
                "@/* -> =web/src/* in \"web\"",
                "c -> =web/c.ts in \"web\"",
                "* -> =web/src/* in \"web\"",
            ]
        );
        assert_eq!(names(read_manifest("", "jsconfig.json", "{}")), [""; 0]);
        assert_eq!(names(read_manifest("", "jsconfig.json", "\"/*")), [""; 0]);
        assert!(is_manifest("tsconfig.json") && !is_manifest("data.json"));
    }
}
