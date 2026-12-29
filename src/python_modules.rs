//! Finds which project file a Python import path refers to.

use std::collections::{BTreeSet, HashMap, HashSet};

/// Python files of the repository, indexed by module path (`pkg/motion`, without extension; a
/// package is its directory).
#[derive(Default)]
pub struct PythonModules {
    files: HashMap<String, Vec<i64>>,
    packages: HashSet<String>,
    dirs: HashSet<String>,
    /// First segment of an import -> directories that contain it.
    roots: HashMap<String, BTreeSet<String>>,
}

/// Where an import path leads inside the repository.
#[derive(Debug, PartialEq)]
pub struct ImportTarget<'a> {
    /// Files of the module (`.py`, then `.pyi`).
    pub files: &'a [i64],
    /// Directory of the module when it is a package with an `__init__` file.
    pub package_dir: Option<String>,
    /// Last segment read from the module (`Motion` in `pkg.motion.Motion`), if any.
    pub owner: Option<&'a str>,
    /// False when the import may also mean an installed module of the same name.
    pub certain: bool,
}

impl PythonModules {
    pub fn build<'p>(paths: impl Iterator<Item = (&'p str, i64)>) -> Self {
        let mut found: Vec<(&str, &str, i64)> = paths
            .filter_map(|(path, id)| {
                let (stem, ext) = path.rsplit_once('.')?;
                matches!(ext, "py" | "pyi").then_some((stem, ext, id))
            })
            .collect();
        found.sort_unstable();

        let mut modules = Self::default();
        for (stem, _, id) in found {
            let (parent, file_name) = split_last(stem);
            let mut is_dir = file_name == "__init__";
            let mut path = if is_dir { parent } else { stem };
            if is_dir {
                modules.packages.insert(path.to_string());
            }
            modules.files.entry(path.to_string()).or_default().push(id);

            // Register the module, then each folder above it until one is already known.
            while !path.is_empty() {
                if is_dir && !modules.dirs.insert(path.to_string()) {
                    break;
                }
                let (dir, name) = split_last(path);
                modules
                    .roots
                    .entry(name.to_string())
                    .or_default()
                    .insert(dir.to_string());
                path = dir;
                is_dir = true;
            }
        }
        modules
    }

    /// `None` when the module is not in the repository.
    pub fn locate<'a>(&'a self, import: &'a str, src_path: &str) -> Option<ImportTarget<'a>> {
        let src_dir = split_last(src_path).0;
        let names = import.trim_start_matches('.');
        let dots = import.len() - names.len();
        let segments: Vec<&str> = names.split('.').filter(|s| !s.is_empty()).collect();

        if dots > 0 {
            let mut base = src_dir;
            for _ in 1..dots {
                if base.is_empty() {
                    return None;
                }
                base = split_last(base).0;
            }
            let (module, used) = self.follow(base, &segments);
            return Some(self.target(module, &segments[used..], true));
        }

        // Python loads `builtins` before anything else: no file can take its place.
        let first = *segments.first()?;
        if first == "builtins" {
            return None;
        }
        let homes = self.roots.get(first)?;
        // The closest folder above the file wins, as when Python runs from there.
        let above = homes
            .iter()
            .filter(|home| self.is_import_root(home) && is_inside(src_dir, home))
            .max_by_key(|home| home.len());
        if let Some(home) = above {
            let (module, used) = self.follow(home, &segments);
            let certain = self.files.contains_key(&module);
            return Some(self.target(module, &segments[used..], certain));
        }
        // Elsewhere (`src/pkg` seen from `tests/`): a lone file is not enough, `tools/json.py`
        // is not what `import json` means.
        let mut elsewhere = homes.iter().filter(|home| self.is_import_root(home));
        if let Some(home) = elsewhere.next() {
            let (module, used) = self.follow(home, &segments);
            let certain = elsewhere.next().is_none()
                && self.files.contains_key(&module)
                && (used > 1 || self.packages.contains(&module));
            return Some(self.target(module, &segments[used..], certain));
        }
        // A sibling inside a package: only right when the file is run as a script.
        let home = homes.iter().find(|home| *home == src_dir)?;
        let (module, used) = self.follow(home, &segments);
        Some(self.target(module, &segments[used..], false))
    }

    /// Absolute imports start from a folder that is not itself a package. The repository root
    /// always counts, even with an `__init__.py`.
    fn is_import_root(&self, dir: &str) -> bool {
        dir.is_empty() || !self.packages.contains(dir)
    }

    /// Follows `segments` from `base` as long as they are modules. Returns the module reached and
    /// how many segments it took.
    fn follow(&self, base: &str, segments: &[&str]) -> (String, usize) {
        let mut module = base.to_string();
        for (used, segment) in segments.iter().enumerate() {
            let next = if module.is_empty() {
                segment.to_string()
            } else {
                format!("{module}/{segment}")
            };
            if !self.files.contains_key(&next) && !self.dirs.contains(&next) {
                return (module, used);
            }
            module = next;
        }
        (module, segments.len())
    }

    fn target<'a>(&'a self, module: String, rest: &[&'a str], certain: bool) -> ImportTarget<'a> {
        ImportTarget {
            files: self.files.get(&module).map_or(&[], Vec::as_slice),
            package_dir: self.packages.contains(&module).then_some(module),
            owner: rest.last().copied(),
            certain,
        }
    }
}

/// `a/b/c` is `("a/b", "c")`, `c` is `("", "c")`.
fn split_last(path: &str) -> (&str, &str) {
    path.rsplit_once('/').unwrap_or(("", path))
}

/// True when `path` is `dir` or lies below it.
pub fn is_inside(path: &str, dir: &str) -> bool {
    dir.is_empty()
        || path
            .strip_prefix(dir)
            .is_some_and(|rest| rest.is_empty() || rest.starts_with('/'))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `(module file, owner, certain)` for `import` seen from `src`, or `None` when external.
    fn locate(paths: &[&str], import: &str, src: &str) -> Option<(String, Option<String>, bool)> {
        let modules =
            PythonModules::build(paths.iter().enumerate().map(|(id, path)| (*path, id as i64)));
        let target = modules.locate(import, src)?;
        let file = target.files.first().map_or("", |&id| paths[id as usize]);
        Some((file.to_string(), target.owner.map(str::to_string), target.certain))
    }

    #[test]
    fn locates_absolute_and_relative_imports() {
        let paths = [
            "src/pkg/__init__.py",
            "src/pkg/motion.py",
            "src/pkg/motion.pyi",
            "src/pkg/sub/__init__.py",
            "src/pkg/sub/deep.py",
            "tests/test_motion.py",
        ];
        let found = |file: &str, owner: Option<&str>, certain| {
            Some((file.to_string(), owner.map(str::to_string), certain))
        };
        let motion = "src/pkg/motion.py";
        assert_eq!(locate(&paths, "pkg.motion", paths[5]), found(motion, None, true));
        assert_eq!(
            locate(&paths, "pkg.motion.Motion", paths[5]),
            found(motion, Some("Motion"), true)
        );
        assert_eq!(locate(&paths, "pkg", paths[5]), found(paths[0], None, true));
        assert_eq!(locate(&paths, ".motion", paths[0]), found(motion, None, true));
        assert_eq!(locate(&paths, "..motion", paths[4]), found(motion, None, true));
        assert_eq!(locate(&paths, ".", paths[1]), found(paths[0], None, true));
        assert_eq!(locate(&paths, "numpy.add", paths[1]), None);
        // `motion` alone is not importable from outside the package.
        assert_eq!(locate(&paths, "motion", paths[5]), None);
        // Above the repository root.
        assert_eq!(locate(&paths, "....x", paths[1]), None);
    }

    #[test]
    fn a_file_named_like_an_installed_module_is_not_certain() {
        // Inside a package, `import json` is the standard one.
        let package = ["pkg/__init__.py", "pkg/json.py", "pkg/a.py"];
        assert_eq!(locate(&package, "json", package[2]).map(|t| t.2), Some(false));
        // So is it for a lone file of an unrelated folder.
        let tools = ["tools/json.py", "app/a.py"];
        assert_eq!(locate(&tools, "json", tools[1]).map(|t| t.2), Some(false));
        // A folder without `__init__.py` may just share its name with an installed package.
        let folder = ["docker/entry.py", "app/a.py"];
        assert_eq!(locate(&folder, "docker", folder[1]).map(|t| t.2), Some(false));
        assert_eq!(locate(&folder, "docker.entry", folder[1]).map(|t| t.2), Some(true));
        // Next to a script, the local file does win.
        let scripts = ["scripts/helpers.py", "scripts/run.py"];
        assert_eq!(locate(&scripts, "helpers", scripts[1]).map(|t| t.2), Some(true));
    }
}
