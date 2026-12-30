//! Links a method call using what is known of the object it is made on (see
//! `ExtractedEdge::receiver`): follows types from one declaration to the next, across files.
//! Python has its own rules, in `db.rs`.

mod cpp;
mod js;
mod js_lib;
mod rust;
mod trail;
mod type_expr;

use std::cell::{OnceCell, RefCell};
use std::collections::{HashMap, HashSet};

use anyhow::Result;
use rusqlite::{Connection, OptionalExtension, Statement, params};

use crate::db::{parent_dir, resolve_relative_path, zig_module_name_for_path};
use crate::extract::receiver::{is_generic, join};
use crate::model::Confidence;
use crate::packages::Package;
use crate::python_modules::is_inside;

/// Target symbol, target file and confidence of an edge.
pub type Link = (Option<i64>, Option<i64>, Confidence);

/// Declarations followed to find one type.
const MAX_STEPS: u32 = 32;

/// What a path leads to.
#[derive(Debug, Clone, PartialEq)]
enum Target {
    Unknown,
    /// Outside of the repository. What comes out of a generic type may be back inside.
    External {
        generic: bool,
    },
    /// Declaration `path` of a file, or the file itself when it is empty.
    Decl {
        file: i64,
        path: String,
    },
}

impl Target {
    const EXTERNAL: Self = Self::External { generic: false };
}

pub struct Receivers<'a> {
    conn: &'a Connection,
    type_stmt: RefCell<Statement<'a>>,
    types_by_name_stmt: RefCell<Statement<'a>>,
    symbol_stmt: RefCell<Statement<'a>>,
    kind_stmt: RefCell<Statement<'a>>,
    member_stmt: RefCell<Statement<'a>>,
    trait_stmt: RefCell<Statement<'a>>,
    implementors_stmt: RefCell<Statement<'a>>,
    files_stmt: RefCell<Statement<'a>>,
    cpp_symbol_stmt: RefCell<Statement<'a>>,
    cpp_named_stmt: RefCell<Statement<'a>>,
    cpp_inside_stmt: RefCell<Statement<'a>>,
    cpp_class_stmt: RefCell<Statement<'a>>,
    js_symbol_stmt: RefCell<Statement<'a>>,
    js_kind_stmt: RefCell<Statement<'a>>,
    js_class_stmt: RefCell<Statement<'a>>,
    file_by_path: &'a HashMap<String, i64>,
    /// Path and language.
    file_info: &'a HashMap<i64, (String, String)>,
    known: RefCell<HashMap<(i64, String), Target>>,
    rust: rust::Memory,
    cpp: cpp::Memory,
    js: js::Memory,
    /// Packages known from their manifest.
    manifests: OnceCell<Vec<Package>>,
    /// Zig package name -> `(file that declares it, type)`.
    packages: OnceCell<HashMap<String, Vec<(i64, String)>>>,
    /// Names of the files and folders of the repository, that a package may come from.
    path_names: OnceCell<HashSet<String>>,
}

impl<'a> Receivers<'a> {
    pub fn new(
        conn: &'a Connection,
        file_by_path: &'a HashMap<String, i64>,
        file_info: &'a HashMap<i64, (String, String)>,
    ) -> Result<Self> {
        let prepare = |sql: &str| conn.prepare(sql).map(RefCell::new);
        Ok(Self {
            conn,
            type_stmt: prepare("SELECT type FROM types WHERE file_id = ?1 AND name = ?2")?,
            types_by_name_stmt: prepare(
                "SELECT t.file_id, t.type FROM types t JOIN files f ON f.id = t.file_id
                 WHERE t.name = ?1 ORDER BY f.path",
            )?,
            symbol_stmt: prepare(
                "SELECT id, 2 * is_declaration + (kind = 'fn') FROM symbols
                 WHERE file_id = ?1 AND qualified_name = ?2 ORDER BY 2, 1",
            )?,
            kind_stmt: prepare(
                // `type Item = ...;` in an `impl` block is not an item of the file.
                "SELECT s.kind FROM symbols s LEFT JOIN symbols p ON p.id = s.parent_id
                 WHERE s.file_id = ?1 AND s.qualified_name = ?2
                   AND NOT (s.kind IN ('type', 'const') AND coalesce(p.kind, '') IN ('impl', 'trait'))",
            )?,
            member_stmt: prepare(
                "SELECT s.id, s.file_id, 2 * s.is_declaration + (s.kind = 'fn')
                 FROM symbols s JOIN files f ON f.id = s.file_id
                 WHERE s.qualified_name = ?1 ORDER BY f.path, s.id",
            )?,
            trait_stmt: prepare(
                "SELECT s.id, p.name, s.is_declaration, p.kind = 'trait'
                 FROM symbols s JOIN symbols p ON p.id = s.parent_id
                 JOIN files f ON f.id = s.file_id
                 WHERE s.name = ?1 AND p.kind IN ('trait', 'impl') ORDER BY f.path, s.id",
            )?,
            // Among `impl Trait for ...`: how many, and how many for unknown types.
            implementors_stmt: prepare(
                "SELECT count(*), coalesce(sum(NOT EXISTS(
                     SELECT 1 FROM symbols t WHERE t.qualified_name = substr(s.qualified_name, ?3)
                        AND t.kind IN ('struct', 'enum', 'trait'))), 0)
                 FROM symbols s WHERE s.qualified_name >= ?1 AND s.qualified_name < ?2",
            )?,
            files_stmt: prepare(
                "SELECT DISTINCT s.file_id, f.path FROM symbols s JOIN files f ON f.id = s.file_id
                 WHERE s.qualified_name = ?1 ORDER BY f.path",
            )?,
            cpp_symbol_stmt: prepare(
                "SELECT s.id, s.file_id, s.kind, s.is_declaration, coalesce(s.signature, '')
                 FROM symbols s JOIN files f ON f.id = s.file_id
                 WHERE s.qualified_name = ?1 AND f.language = 'cpp' ORDER BY f.path, s.id",
            )?,
            cpp_named_stmt: prepare(
                "SELECT s.file_id, s.qualified_name FROM symbols s JOIN files f ON f.id = s.file_id
                 WHERE s.name = ?1 AND f.language = 'cpp'",
            )?,
            cpp_class_stmt: prepare(
                "SELECT DISTINCT s.qualified_name FROM symbols s JOIN files f ON f.id = s.file_id
                 WHERE s.name = ?1 AND s.kind IN ('class', 'struct') AND f.language = 'cpp'",
            )?,
            cpp_inside_stmt: prepare(
                "SELECT 1 FROM symbols s JOIN files f ON f.id = s.file_id
                 WHERE s.qualified_name >= ?1 AND s.qualified_name < ?2 AND f.language = 'cpp'
                   AND s.kind = 'mod'",
            )?,
            // Without the functions declared in a function, unless their line is given.
            js_symbol_stmt: prepare(
                "SELECT s.id, s.kind, s.is_declaration FROM symbols s
                 LEFT JOIN symbols p ON p.id = s.parent_id
                 WHERE s.file_id = ?1 AND s.qualified_name = ?2
                   AND CASE WHEN ?3 IS NULL
                       THEN s.kind != 'fn' OR coalesce(p.kind, '') NOT IN ('fn', 'method')
                       ELSE s.start_line = ?3 END
                   AND (?4 IS NULL OR p.start_line = ?4)
                 ORDER BY s.id",
            )?,
            js_kind_stmt: prepare("SELECT kind FROM symbols WHERE id = ?1")?,
            js_class_stmt: prepare(
                "SELECT DISTINCT s.file_id FROM symbols s JOIN files f ON f.id = s.file_id
                 WHERE s.qualified_name = ?1 AND s.kind IN ('class', 'interface')
                   AND f.language IN ('javascript', 'typescript')",
            )?,
            file_by_path,
            file_info,
            known: RefCell::new(HashMap::new()),
            rust: rust::Memory::default(),
            cpp: cpp::Memory::default(),
            js: js::Memory::default(),
            manifests: OnceCell::new(),
            packages: OnceCell::new(),
            path_names: OnceCell::new(),
        })
    }

    /// `by_name_only` is the link that the name alone gives: kept as a guess when the receiver
    /// proves nothing.
    pub fn resolve(
        &self,
        src_file: i64,
        dst_name: &str,
        receiver: &str,
        by_name_only: Link,
    ) -> Result<Link> {
        if receiver == "?" {
            return Ok(guess(by_name_only));
        }
        match self.language(src_file) {
            "rust" => return self.resolve_rust(src_file, dst_name, receiver, by_name_only),
            "cpp" => return self.resolve_cpp(src_file, dst_name, receiver, by_name_only),
            "javascript" | "typescript" => {
                return self.resolve_js(src_file, dst_name, receiver, by_name_only);
            }
            _ => {}
        }
        let member = dst_name.rsplit("::").next().unwrap_or(dst_name);
        let found = match self.eval(src_file, receiver, MAX_STEPS)? {
            Target::Decl { file, path } => self.step(file, &path, member, MAX_STEPS)?,
            other => other,
        };
        Ok(match found {
            Target::External { .. } => (None, None, Confidence::External),
            Target::Decl { file, path } if !path.is_empty() => match self.symbols(file, &path)?[..]
            {
                [] => guess(by_name_only),
                [only] => (Some(only), None, Confidence::Exact),
                [first, ..] => (Some(first), None, Confidence::Ambiguous),
            },
            _ => guess(by_name_only),
        })
    }

    /// Empty for a file that is not in the index.
    fn path_of(&self, file: i64) -> &str {
        self.file_info.get(&file).map_or("", |(path, _)| path)
    }

    fn language(&self, file: i64) -> &str {
        self.file_info
            .get(&file)
            .map_or("", |(_, language)| language)
    }

    fn packages_of(&self, language: &str) -> Result<Vec<&Package>> {
        if self.manifests.get().is_none() {
            let _ = self.manifests.set(load_packages(self.conn)?);
        }
        let packages = self.manifests.get().map_or(&[][..], |p| p);
        Ok(packages.iter().filter(|p| p.language == language).collect())
    }

    fn eval(&self, home: i64, expr: &str, steps: u32) -> Result<Target> {
        if expr == "?" || steps == 0 {
            return Ok(Target::Unknown);
        }
        let key = (home, expr.to_string());
        if let Some(target) = self.known.borrow().get(&key) {
            return Ok(target.clone());
        }
        let target = self.follow(home, expr, steps)?;
        // Close to the limit, the answer depends on the way that led here.
        if steps > MAX_STEPS / 2 {
            self.known.borrow_mut().insert(key, target.clone());
        }
        Ok(target)
    }

    fn follow(&self, home: i64, expr: &str, steps: u32) -> Result<Target> {
        let mut segments = expr[1..].split("::").peekable();
        let mut target = if expr.starts_with('%') {
            self.package(home, segments.next().unwrap_or(""), steps)?
        } else {
            let file = match segments.next_if(|s| s.ends_with(".zig")) {
                Some(import) => {
                    let path = resolve_relative_path(self.path_of(home), import);
                    self.file_by_path.get(&path).copied()
                }
                None => Some(home),
            };
            match file {
                Some(file) => Target::Decl {
                    file,
                    path: String::new(),
                },
                None => return Ok(Target::Unknown),
            }
        };
        for segment in segments.filter(|s| !s.is_empty()) {
            target = match target {
                Target::Unknown | Target::External { generic: true } => return Ok(Target::Unknown),
                Target::External { .. } => Target::External {
                    generic: is_generic(segment),
                },
                Target::Decl { file, path } => self.step(file, &path, segment, steps)?,
            };
        }
        Ok(target)
    }

    /// Where `segment` leads from the declaration `path` of a file.
    fn step(&self, file: i64, path: &str, segment: &str, steps: u32) -> Result<Target> {
        let name = join(path, segment);
        if let Some(ty) = self.type_of(file, &name)? {
            return self.eval(file, &ty, steps - 1);
        }
        if let Some(function) = segment.strip_suffix("()") {
            // The function may be an alias of another one.
            let Some(alias) = self.type_of(file, &join(path, function))? else {
                return Ok(Target::Unknown);
            };
            return Ok(match self.eval(file, &alias, steps - 1)? {
                Target::Decl { file, path } => match self.type_of(file, &format!("{path}()"))? {
                    Some(ty) => self.eval(file, &ty, steps - 1)?,
                    None => Target::Unknown,
                },
                Target::External { generic: false } => Target::External {
                    generic: is_generic(segment),
                },
                _ => Target::Unknown,
            });
        }
        if !self.symbols(file, &name)?.is_empty() {
            return Ok(Target::Decl { file, path: name });
        }
        // `Kind.air`: every value of an enum has its type.
        match self.type_of(file, &join(path, "*"))? {
            Some(ty) => self.eval(file, &ty, steps - 1),
            None => Ok(Target::Unknown),
        }
    }

    fn type_of(&self, file: i64, name: &str) -> Result<Option<String>> {
        let mut stmt = self.type_stmt.borrow_mut();
        Ok(stmt
            .query_row(params![file, name], |r| r.get(0))
            .optional()?)
    }

    /// Symbols of a file with this qualified name: definitions before declarations, and members
    /// before functions, which are here those of a local type.
    fn symbols(&self, file: i64, qualified_name: &str) -> Result<Vec<i64>> {
        let mut stmt = self.symbol_stmt.borrow_mut();
        let found: Vec<(i64, i64)> = stmt
            .query_map(params![file, qualified_name], |r| {
                Ok((r.get(0)?, r.get(1)?))
            })?
            .collect::<rusqlite::Result<_>>()?;
        let best = found.first().map(|f| f.1);
        Ok(found
            .into_iter()
            .filter(|f| Some(f.1) == best)
            .map(|f| f.0)
            .collect())
    }

    fn package(&self, home: i64, name: &str, steps: u32) -> Result<Target> {
        if name == "std" {
            // The repository may be the standard library itself.
            let std = ["std.zig", "lib/std/std.zig"]
                .iter()
                .find_map(|p| self.file_by_path.get(*p));
            return Ok(std.map_or(Target::EXTERNAL, |&file| Target::Decl {
                file,
                path: String::new(),
            }));
        }
        if name == "builtin" {
            return Ok(Target::EXTERNAL);
        }
        if self.packages.get().is_none() {
            let _ = self.packages.set(self.load_zig_packages()?);
        }
        let declared = self
            .packages
            .get()
            .and_then(|p| p.get(name))
            .map_or(&[][..], |d| d);
        // The closest `build.zig` first: the one of the folder that holds this file.
        let closest = declared
            .iter()
            .filter(|(file, _)| is_inside(self.path_of(home), parent_dir(self.path_of(*file))))
            .max_by_key(|(file, _)| parent_dir(self.path_of(*file)).len());
        match (closest, declared) {
            (Some((file, ty)), _) | (None, [(file, ty)]) => self.eval(*file, ty, steps - 1),
            (None, []) if !self.path_names().contains(name) => Ok(Target::EXTERNAL),
            _ => Ok(Target::Unknown),
        }
    }

    fn load_zig_packages(&self) -> Result<HashMap<String, Vec<(i64, String)>>> {
        let mut packages: HashMap<String, Vec<(i64, String)>> = HashMap::new();
        let mut stmt = self.conn.prepare(
            "SELECT substr(t.name, 2), t.file_id, t.type FROM types t JOIN files f ON f.id = t.file_id
             WHERE t.name >= '%' AND t.name < '&' ORDER BY f.path, t.name",
        )?;
        let mut rows = stmt.query([])?;
        while let Some(row) = rows.next()? {
            let declaration = (row.get(1)?, row.get(2)?);
            packages.entry(row.get(0)?).or_default().push(declaration);
        }
        Ok(packages)
    }

    fn path_names(&self) -> &HashSet<String> {
        self.path_names.get_or_init(|| {
            let mut names = HashSet::new();
            for path in self.file_by_path.keys() {
                if let Some(stem) = zig_module_name_for_path(path) {
                    names.insert(stem.to_string());
                    names.extend(path.split('/').rev().skip(1).map(str::to_string));
                }
            }
            names
        })
    }
}

/// Packages known from their manifest, in a stable order.
pub fn load_packages(conn: &Connection) -> Result<Vec<Package>> {
    let mut stmt = conn
        .prepare("SELECT language, name, path, dir FROM packages ORDER BY language, name, path")?;
    let packages = stmt.query_map([], |r| {
        Ok(Package {
            language: r.get(0)?,
            name: r.get(1)?,
            path: r.get(2)?,
            dir: r.get(3)?,
        })
    })?;
    Ok(packages.collect::<rusqlite::Result<_>>()?)
}

fn guess(by_name_only: Link) -> Link {
    match by_name_only {
        (Some(id), file, _) => (Some(id), file, Confidence::Ambiguous),
        unresolved => unresolved,
    }
}

/// Names that a receiver depends on: its link may change when one of them does.
pub fn names_in(receiver: &str) -> impl Iterator<Item = &str> {
    receiver
        .split(|c: char| !c.is_alphanumeric() && !matches!(c, '_' | '-'))
        .filter(|name| !name.is_empty())
}

/// What a change of this declaration is known by: its last name, `*` for the `use module::*` of a
/// file, and `^` when it can reach calls that do not name it: the base classes of a C++ class (a
/// method may be redefined) and its operators (`[]`, `->`).
pub fn declaration_marks(name: &str) -> impl Iterator<Item = &str> {
    let last = names_in(name).last().unwrap_or("*");
    let is_far_reaching = name.ends_with('^') || last == "operator";
    [Some(last), is_far_reaching.then_some("^")]
        .into_iter()
        .flatten()
}

/// Adds to `changed` the names of the declarations whose type goes through a changed one, or
/// through a package when `packages_changed`.
pub fn extend_changed_names(
    conn: &Connection,
    changed: &mut HashSet<String>,
    packages_changed: bool,
) -> Result<()> {
    if changed.is_empty() && !packages_changed {
        return Ok(());
    }
    let mut stmt = conn.prepare("SELECT name, type FROM types")?;
    let mut pending: Vec<(String, String)> = stmt
        .query_map([], |r| Ok((r.get(0)?, r.get(1)?)))?
        .collect::<rusqlite::Result<_>>()?;
    loop {
        let before = pending.len();
        pending.retain(|(name, ty)| {
            let is_changed = packages_changed && ty.starts_with('%')
                || names_in(ty).any(|n| changed.contains(n));
            if is_changed {
                // The names that `using namespace a;` brings are only followed in C++.
                let marks =
                    declaration_marks(name).map(|mark| if mark == "*" { "^" } else { mark });
                changed.extend(marks.map(str::to_string));
            }
            !is_changed
        });
        if pending.len() == before {
            return Ok(());
        }
    }
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use super::*;
    use crate::db::Database;
    use crate::scanner::scan_repo;

    struct Repo {
        dir: PathBuf,
        db: Database,
    }

    impl Repo {
        /// `ext`: extension of unrelated files, added so that later scans are incremental.
        fn new(name: &str, ext: &str, files: &[(&str, &str)]) -> Self {
            let dir = std::env::temp_dir().join(format!("cairn-{name}-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&dir);
            let repo = Self {
                db: {
                    std::fs::create_dir_all(&dir).unwrap();
                    Database::open(&dir.join("index.db")).unwrap()
                },
                dir,
            };
            for i in 0..4 * files.len() + 4 {
                repo.write(&format!("filler/f{i}.{ext}"), "\n");
            }
            for (path, text) in files {
                repo.write(path, text);
            }
            repo
        }

        fn write(&self, path: &str, text: &str) {
            let path = self.dir.join("repo").join(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        }

        fn remove(&self, path: &str) {
            std::fs::remove_file(self.dir.join("repo").join(path)).unwrap();
        }

        /// `line callee confidence [target]` for each call of a file, after a scan.
        fn links(&mut self, path: &str) -> Vec<String> {
            scan_repo(&self.dir.join("repo"), &mut self.db, false).unwrap();
            read_links(&self.dir.join("index.db"), path)
        }

        /// Scans and checks that a new index would hold the same links.
        fn check_against_new_index(&mut self, path: &str) {
            let links = self.links(path);
            let new = self.dir.join("new.db");
            for suffix in ["", "-wal", "-shm"] {
                let _ = std::fs::remove_file(self.dir.join(format!("new.db{suffix}")));
            }
            let mut db = Database::open(&new).unwrap();
            scan_repo(&self.dir.join("repo"), &mut db, false).unwrap();
            assert_eq!(links, read_links(&new, path));
        }
    }

    impl Drop for Repo {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.dir);
        }
    }

    fn read_links(db: &std::path::Path, path: &str) -> Vec<String> {
        let conn = Connection::open(db).unwrap();
        let mut stmt = conn
            .prepare(
                "SELECT e.line || ' ' || e.dst_name || ' ' || e.confidence
                        || coalesce(' ' || tf.path || ':' || s.qualified_name, '')
                 FROM edges e
                 JOIN files f ON f.id = e.src_file_id
                 LEFT JOIN symbols s ON s.id = e.dst_symbol_id
                 LEFT JOIN files tf ON tf.id = s.file_id
                 WHERE e.kind = 'calls' AND f.path = ?1
                 ORDER BY e.line, e.dst_name",
            )
            .unwrap();
        stmt.query_map(params![path], |r| r.get(0))
            .unwrap()
            .collect::<rusqlite::Result<_>>()
            .unwrap()
    }

    /// Links of the last file, after checking that they survive the removal and the return of
    /// each file.
    fn links_of_last(name: &str, ext: &str, files: &[(&str, &str)]) -> Vec<String> {
        let mut repo = Repo::new(name, ext, files);
        let last = files[files.len() - 1].0;
        let links = repo.links(last);
        for (path, text) in files {
            repo.remove(path);
            repo.check_against_new_index(last);
            repo.write(path, text);
            assert_eq!(repo.links(last), links, "after {path} came back");
        }
        links
    }

    const ZIG_MOTION: &str = "const std = @import(\"std\");
pub const Motion = struct {
    cache: Cache = .{},
    names: std.ArrayList(Motion) = .empty,
    pub fn init() !Motion { return .{}; }
    pub fn at(self: *Motion) void { _ = self; }
    pub fn append(self: *Motion) void { _ = self; }
};
pub const Cache = struct {
    pub const empty: Cache = .{};
    pub fn fetch(self: *Cache) ?*Motion { _ = self; return null; }
};
pub fn Pool(comptime T: type) type {
    return struct { items: []T, pub fn take(self: *@This()) void { _ = self; } };
}
pub fn make() *Motion { return undefined; }
";

    #[test]
    fn zig_calls_link_only_to_what_they_are_made_on() {
        let links = links_of_last(
            "zig-recv",
            "zig",
            &[
                ("src/motion.zig", ZIG_MOTION),
                (
                    "src/root.zig",
                    "pub const motion = @import(\"motion.zig\");\npub const Alias = motion.Motion;\npub const build = motion.make;\n",
                ),
                (
                    "build.zig",
                    "pub fn build(b: *std.Build) void {
    const mod = b.addModule(\"engine\", .{ .root_source_file = b.path(\"src/root.zig\") });
    const dep = b.dependency(\"physics\", .{});
    b.addExecutable(.{ .imports = &.{
        .{ .name = \"engine\", .module = mod },
        .{ .name = \"physics\", .module = dep.module(\"physics\") },
    } });
}
",
                ),
                (
                    "src/use.zig",
                    "const std = @import(\"std\");
const lib = @import(\"physics\");
const engine = @import(\"engine\");
const motion = @import(\"motion.zig\");
const Motion = motion.Motion;
const Own = struct { m: Motion, body: lib.Body, list: std.ArrayList(Motion),
    fn go(self: *Own, x: anytype, w: *lib.World, gpa: std.mem.Allocator) !void {
        lib.at();
        w.at();
        self.body.at();
        x.at();
        self.m.at();
        self.m.cache.fetch().?.at();
        (try Motion.init()).at();
        var a = try Motion.init();
        a.at();
        engine.Alias.at(&a);
        engine.build().at();
        self.list.append(a);
        a.names.append(a);
        self.list.items[0].at();
        const b = try gpa.create(Motion);
        b.at();
        if (motion.Cache.empty.fetch()) |m| m.at();
        var pool: motion.Pool(Motion) = undefined;
        pool.take();
        const c: Motion = try .init();
        c.missing();
    }
};
",
                ),
            ],
        );
        assert_eq!(
            links,
            [
                "8 at external",
                "9 at external",
                "10 at external",
                "11 at ambiguous src/motion.zig:Motion::at",
                "12 at exact src/motion.zig:Motion::at",
                "13 at exact src/motion.zig:Motion::at",
                "13 fetch exact src/motion.zig:Cache::fetch",
                "14 Motion::init exact src/motion.zig:Motion::init",
                "14 at exact src/motion.zig:Motion::at",
                "15 Motion::init exact src/motion.zig:Motion::init",
                "16 at exact src/motion.zig:Motion::at",
                "17 Alias::at exact src/motion.zig:Motion::at",
                "18 at exact src/motion.zig:Motion::at",
                "18 build exact src/motion.zig:make",
                "19 append external",
                "20 append external",
                "21 at ambiguous src/motion.zig:Motion::at",
                "22 create external",
                "23 at exact src/motion.zig:Motion::at",
                "24 at exact src/motion.zig:Motion::at",
                "24 fetch exact src/motion.zig:Cache::fetch",
                "25 motion::Pool exact src/motion.zig:Pool",
                "26 take exact src/motion.zig:Pool::take",
                "27 Motion::init exact src/motion.zig:Motion::init",
                "28 missing unresolved",
            ]
        );
    }

    #[test]
    fn zig_files_of_the_same_name_are_not_mixed_up() {
        let links = links_of_last(
            "zig-homonyms",
            "zig",
            &[
                (
                    "a/field.zig",
                    "pub const Fe = struct { pub fn add(a: Fe) void { _ = a; } };\n",
                ),
                ("b/field.zig", "pub const Fe = struct { x: u8 };\n"),
                (
                    "b/use.zig",
                    "const Fe = @import(\"field.zig\").Fe;
const Other = @import(\"../a/field.zig\").Fe;
fn f(x: Fe, y: Other) void {
    x.add();
    y.add();
    const at = struct { fn at() void {} }.at;
    at();
}
",
                ),
            ],
        );
        assert_eq!(
            links,
            [
                "4 add ambiguous a/field.zig:Fe::add",
                "5 add exact a/field.zig:Fe::add",
                "7 at ambiguous b/use.zig:at",
            ]
        );
    }

    #[test]
    fn a_type_that_changes_relinks_the_calls_that_go_through_it() {
        let a = "pub const A = struct { pub fn at() void {} };\n";
        let b = "pub const B = struct { pub fn at() void {} };\n";
        let to = |name: &str, file: &str| {
            format!(
                "pub const Target = @import(\"{file}\").{name};\npub const x: Target = .{{}};\n"
            )
        };
        let mut repo = Repo::new(
            "zig-chain",
            "zig",
            &[
                ("a.zig", a),
                ("b.zig", b),
                ("mid.zig", &to("A", "a.zig")),
                (
                    "use.zig",
                    "const mid = @import(\"mid.zig\");\nfn f() void {\n    mid.x.at();\n}\n",
                ),
            ],
        );
        assert_eq!(repo.links("use.zig"), ["3 at exact a.zig:A::at"]);
        repo.write("mid.zig", &to("B", "b.zig"));
        assert_eq!(repo.links("use.zig"), ["3 at exact b.zig:B::at"]);
        repo.write("mid.zig", &to("C", "gone.zig"));
        repo.check_against_new_index("use.zig");
    }

    const RUST_MOTION: &str = "use std::collections::HashMap;
pub type Reply<T> = Result<T, String>;
#[derive(Default, Clone)]
pub struct Motion { pub cache: Cache, names: Vec<Motion>, pub parts: (u8, Cache) }
impl Motion {
    pub const REST: Self = Self::new();
    pub fn new() -> Self { Motion::default() }
    pub fn load(path: &str) -> Reply<Self> { todo!() }
    pub fn at(&self) -> f32 { 0. }
    pub fn get(&self) -> Option<&Cache> { None }
    pub fn all() -> Vec<(String, Motion)> { Vec::new() }
}
impl std::ops::Sub for Motion { type Output = Motion; fn sub(self, o: Self) -> Self::Output { self } }
#[derive(Default, Clone)]
pub struct Cache;
impl Cache { pub fn fetch(&self) {} pub fn len_m(&self) {} }
pub enum Kind { Rock(Motion), Wat { m: Motion } }
impl Kind { pub fn name(&self) {} }
pub struct Handle(Motion);
impl std::ops::Deref for Handle { type Target = Motion; fn deref(&self) -> &Motion { &self.0 } }
pub fn make() -> Motion { Motion::new() }
";

    #[test]
    fn rust_calls_link_only_to_what_they_are_made_on() {
        let links = links_of_last(
            "rust-recv",
            "rs",
            &[
                ("Cargo.toml", "[package]\nname = \"my-game\"\n"),
                ("src/motion.rs", RUST_MOTION),
                (
                    "src/lib.rs",
                    "pub mod motion;\npub mod prelude { pub use crate::motion::*; }\nmod user;\n",
                ),
                (
                    "src/user.rs",
                    "use crate::motion::{Handle, Kind, Motion, make};
use rusqlite::Row;
use std::collections::HashMap;
use std::sync::{Arc, Mutex};
struct Own { m: Arc<Motion>, map: HashMap<String, Motion>, lock: Mutex<Motion>, row: Row }
impl Own {
    fn go(&self, row: &Row, any: impl Fn(u8) -> u8, v: &[Motion]) -> Result<(), String> {
        row.get(0);
        self.row.at();
        self.map.get(\"a\").unwrap().at();
        self.map.get(\"b\");
        self.m.at();
        self.m.cache.fetch();
        self.lock.lock().unwrap().get().unwrap().fetch();
        Motion::load(\"x\")?.at();
        if let Ok(m) = Motion::load(\"y\") { m.at(); }
        for (i, m) in v.iter().enumerate() { m.at(); i.at(); }
        let (_, second) = Motion::all().into_iter().next().unwrap();
        second.at();
        v.iter().filter(|m| m.at() > 0.).count();
        let at = |x: u8| x;
        at(3);
        make().at();
        (make() - make()).at();
        Motion::REST.at();
        make().parts.1.len_m();
        rusqlite::open().at();
        assert!(make().at() > 0. && row.at());
        Ok(())
    }
    fn kinds(k: Kind, h: Handle, s: &str, o: Vec<Box<Motion>>) {
        match k { Kind::Rock(m) => m.at(), Kind::Wat { m } => m.at() };
        h.at();
        s.at();
        o[0].at();
        k.name();
        make().missing();
    }
}
",
                ),
            ],
        );
        let at = "at exact src/motion.rs:Motion::at";
        let expected: Vec<String> = [
            "8 get external",
            "9 at external",
            &format!("10 {at}"),
            "10 get external",
            "10 unwrap external",
            "11 get external",
            &format!("12 {at}"),
            "13 fetch exact src/motion.rs:Cache::fetch",
            "14 fetch exact src/motion.rs:Cache::fetch",
            "14 get exact src/motion.rs:Motion::get",
            "14 lock external",
            "15 Motion::load exact src/motion.rs:Motion::load",
            &format!("15 {at}"),
            "16 Motion::load exact src/motion.rs:Motion::load",
            &format!("16 {at}"),
            &format!("17 {at}"),
            "17 at ambiguous src/motion.rs:Motion::at",
            "17 enumerate external",
            "18 Motion::all exact src/motion.rs:Motion::all",
            "18 next external",
            &format!("19 {at}"),
            &format!("20 {at}"),
            "20 count external",
            "22 at external",
            &format!("23 {at}"),
            "23 make exact src/motion.rs:make",
            &format!("24 {at}"),
            "24 make exact src/motion.rs:make",
            &format!("25 {at}"),
            "26 len_m exact src/motion.rs:Cache::len_m",
            "26 make exact src/motion.rs:make",
            "27 at ambiguous src/motion.rs:Motion::at",
            "27 rusqlite::open external",
            &format!("28 {at}"),
            "28 at external",
            "28 make exact src/motion.rs:make",
            &format!("32 {at}"),
            &format!("32 {at}"),
            &format!("33 {at}"),
            "34 at external",
            &format!("35 {at}"),
            "36 name exact src/motion.rs:Kind::name",
            "37 make exact src/motion.rs:make",
            "37 missing unresolved",
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        let unwraps = |l: &&String| {
            !l.contains(" unwrap ") && !l.contains(" iter ") && !l.contains(" into_iter ")
        };
        assert_eq!(
            links.iter().filter(unwraps).collect::<Vec<_>>(),
            expected.iter().filter(unwraps).collect::<Vec<_>>()
        );
    }

    #[test]
    fn rust_imports_lead_to_the_right_file() {
        let links = links_of_last(
            "rust-paths",
            "rs",
            &[
                ("Cargo.toml", "[workspace]\nmembers = [\"core\", \"app\"]\n"),
                ("core/Cargo.toml", "[package]\nname = \"game-core\"\n"),
                (
                    "core/src/lib.rs",
                    "mod shapes;\npub use shapes::*;\npub use gone::*;\npub mod prelude { pub use crate::Rock; }\n",
                ),
                (
                    "core/src/shapes.rs",
                    "mod tests { use crate::Rock; }\npub struct Rock;\nimpl Rock { pub fn new() -> Self { Rock } pub fn at(&self) {} }\npub fn at() {}\n",
                ),
                ("app/Cargo.toml", "[package]\nname = \"app\"\n"),
                (
                    "app/src/main.rs",
                    "mod grid;\nuse game_core::prelude::*;\nstruct Tree;\nimpl Tree { fn at(&self) {} fn new() -> Tree { Tree } }\n",
                ),
                (
                    "app/src/grid.rs",
                    "pub struct Rock;\nimpl Rock { pub fn new() -> Self { Rock } }\nimpl crate::Tree { fn far(&self) {} }\n",
                ),
                (
                    "app/src/tests.rs",
                    "use super::*;
use game_core::at as place;
use other_lib::Rock as Other;
fn t(chrono: u8) {
    Rock::new().at();
    grid::Rock::new().at();
    Tree::new().at();
    Tree::new().far();
    Other::new().at();
    game_core::at();
    place();
    other_lib::at();
}
",
                ),
            ],
        );
        assert_eq!(
            links,
            [
                "5 Rock::new exact core/src/shapes.rs:Rock::new",
                "5 at exact core/src/shapes.rs:Rock::at",
                "6 Rock::new exact app/src/grid.rs:Rock::new",
                "6 at ambiguous core/src/shapes.rs:at",
                "7 Tree::new exact app/src/main.rs:Tree::new",
                "7 at exact app/src/main.rs:Tree::at",
                "8 Tree::new exact app/src/main.rs:Tree::new",
                "8 far exact app/src/grid.rs:Tree::far",
                "9 Other::new external",
                "9 at ambiguous core/src/shapes.rs:at",
                "10 game_core::at exact core/src/shapes.rs:at",
                "11 at exact core/src/shapes.rs:at",
                "12 other_lib::at external",
            ]
        );
    }

    #[test]
    fn rust_trait_calls_may_go_to_every_implementation() {
        let files = [
            ("Cargo.toml", "[package]\nname = \"t\"\n"),
            (
                "src/draw.rs",
                "pub trait Shape { fn area(&self); }
pub trait Draw: Shape { fn draw(&self); fn once(&self); fn twice(&self) { self.once() } }
impl Draw for f32 { fn draw(&self) {} }
pub struct A;
impl Shape for A { fn area(&self) {} }
impl Draw for A { fn draw(&self) {} fn once(&self) {} }
",
            ),
            ("src/lib.rs", "pub mod draw;\npub mod use_it;\n"),
            (
                "src/use_it.rs",
                "use crate::draw::*;
fn f<T: Draw>(t: T, d: &dyn Draw, a: &A, i: impl Draw, p: std::path::PathBuf) {
    t.draw();
    d.draw();
    d.once();
    i.area();
    a.draw();
    a.twice();
    p.draw();
}
",
            ),
        ];
        assert_eq!(
            links_of_last("rust-traits", "rs", &files),
            [
                "3 draw ambiguous src/draw.rs:Draw::draw",
                "4 draw ambiguous src/draw.rs:Draw::draw",
                "5 once exact src/draw.rs:A::once",
                "6 area exact src/draw.rs:A::area",
                "7 draw exact src/draw.rs:A::draw",
                "8 twice exact src/draw.rs:Draw::twice",
                "9 draw ambiguous src/draw.rs:f32::draw",
            ]
        );
    }

    #[test]
    fn rust_associated_types_stay_in_their_block() {
        let links = links_of_last(
            "rust-assoc",
            "rs",
            &[
                ("Cargo.toml", "[package]\nname = \"assoc\"\n"),
                ("src/lib.rs", "pub mod area;\npub mod mesh;\npub mod ring;\npub mod user;\n"),
                ("src/ring.rs", "pub struct Ring;\nimpl Ring { pub fn new() -> Self { Ring } }\n"),
                (
                    "src/area.rs",
                    "use crate::ring::Ring;
pub struct Area;
impl Area { pub fn build(&self) {} }
pub trait Measure { type Output; fn measure(&self) -> Self::Output; }
impl Measure for Ring { type Output = Area; fn measure(&self) -> Self::Output { Area } }
impl std::ops::Mul<f32> for Ring { type Output = Ring; fn mul(self, k: f32) -> Self::Output { self } }
impl std::ops::Mul<Area> for Ring { type Output = Area; fn mul(self, a: Area) -> Self::Output { a } }
",
                ),
                (
                    "src/mesh.rs",
                    "use crate::ring::Ring;
pub struct Builder;
impl Builder { pub fn build(&self) {} }
pub trait Meshable { type Output; fn mesh(&self) -> Self::Output; }
impl Meshable for Ring { type Output = Builder; fn mesh(&self) -> Self::Output { Builder } }
",
                ),
                (
                    "src/user.rs",
                    "use crate::{area::*, mesh::*, ring::Ring};
fn f(r: Ring, k: f32) {
    r.mesh().build();
    r.measure().build();
    (r * k).build();
}
",
                ),
            ],
        );
        assert_eq!(
            links,
            [
                "3 build exact src/mesh.rs:Builder::build",
                "3 mesh exact src/mesh.rs:Ring::mesh",
                "4 build exact src/area.rs:Area::build",
                "4 measure exact src/area.rs:Ring::measure",
                "5 build ambiguous src/area.rs:Area::build",
            ]
        );
    }

    #[test]
    fn a_guess_does_not_depend_on_the_order_of_the_scans() {
        for (ext, text, call) in [
            (
                "rs",
                "pub struct A;\nimpl A { pub fn at(&self) {} }\n",
                "fn f() {\n    what!().at();\n}\n",
            ),
            (
                "zig",
                "pub const A = struct { pub fn at(_: A) void {} };\n",
                "fn f(x: anytype) void {\n    x.at();\n}\n",
            ),
            (
                "py",
                "class A:\n    def at(self): pass\n",
                "def f(x):\n    x.at()\n",
            ),
            (
                "cpp",
                "struct A { void at() {} };\n",
                "void f() {\n  what(1).at();\n}\n",
            ),
        ] {
            let [a, b, user] = ["a", "b", "user"].map(|name| format!("{name}.{ext}"));
            let mut repo = Repo::new("guess-order", ext, &[(&a, text), (&b, text), (&user, call)]);
            let guess = repo.links(&user);
            assert!(
                guess[0].contains(&format!("at ambiguous {a}:")),
                "{guess:?}"
            );
            repo.remove(&a);
            assert!(repo.links(&user)[0].contains(&b));
            repo.write(&a, text);
            assert_eq!(repo.links(&user), guess);
            repo.check_against_new_index(&user);
        }
    }

    #[test]
    fn rust_imports_that_go_round_in_circles_end() {
        let mut files = vec![(
            "Cargo.toml".to_string(),
            "[package]\nname = \"loops\"\n".to_string(),
        )];
        let modules = 30;
        let list = |f: &dyn Fn(usize) -> String| (0..modules).map(f).collect::<String>();
        files.push((
            "src/lib.rs".into(),
            list(&|i| format!("pub mod m{i};\npub use m{i}::*;\n")),
        ));
        for i in 0..modules {
            let globs = list(&|j| {
                format!(
                    "pub use lib{j}::*;\npub use Kind{j}::*;\npub use crate::m{}::*;\n",
                    (i + j) % 40
                )
            });
            let next = (i + 1) % modules;
            let own = format!(
                "use super::*;\npub use crate::T{i};\npub type A{i}<T> = crate::A{next}<T>;
trait Q{i}: Q{next} {{ fn q(&self) {{ self.nothing(); }} }}
fn f{i}(a: A{i}<u8>, t: T{i}) {{ a.at(); t.at(); missing(); lib::at(); }}\n"
            );
            files.push((format!("src/m{i}.rs"), globs + &own));
        }
        let files: Vec<(&str, &str)> = files
            .iter()
            .map(|(p, t)| (p.as_str(), t.as_str()))
            .collect();
        let start = std::time::Instant::now();
        let mut repo = Repo::new("rust-loops", "rs", &files);
        repo.check_against_new_index("src/m0.rs");
        assert!(start.elapsed().as_secs() < 30, "{:?}", start.elapsed());
    }

    #[test]
    fn a_manifest_that_changes_relinks_the_calls_that_go_through_it() {
        let mut repo = Repo::new(
            "rust-manifest",
            "rs",
            &[
                ("a/Cargo.toml", "[package]\nname = \"a\"\n"),
                (
                    "a/src/lib.rs",
                    "pub struct A;\nimpl A { pub fn at(&self) {} }\n",
                ),
                ("b/Cargo.toml", "[package]\nname = \"b\"\n"),
                ("b/src/lib.rs", "fn f(x: a::A) {\n    x.at();\n}\n"),
            ],
        );
        assert_eq!(
            repo.links("b/src/lib.rs"),
            ["2 at exact a/src/lib.rs:A::at"]
        );
        repo.write("a/Cargo.toml", "[package]\nname = \"renamed\"\n");
        assert_eq!(repo.links("b/src/lib.rs"), ["2 at external"]);
        repo.write("b/src/lib.rs", "fn f(x: renamed::A) {\n    x.at();\n}\n");
        assert_eq!(
            repo.links("b/src/lib.rs"),
            ["2 at exact a/src/lib.rs:A::at"]
        );
        repo.check_against_new_index("b/src/lib.rs");
    }

    const CPP_MOTION: &str = "#pragma once
#include <vector>
namespace a {
struct Vec { Vec operator+(const Vec& o) const; float norm() const; };
class Motion {
public:
  Vec at(float t) const;
  virtual void draw();
  Motion& append(const Motion& m);
  Vec& operator[](int i);
  int size() const;
  static Motion load(const char* p);
  friend Motion blend(const Motion& a, const Motion& b);
};
using MotionList = std::vector<Motion>;
Motion make();
class Walk : public Motion { public: void draw() override; void step(); };
struct Pose : ext::Base { void hold(); };
template <typename T> class Pool {
public:
  T* get(int i);
  T& operator[](int i);
  T* begin();
  void clear();
};
template <typename T> class Handle { public: T* operator->(); void reset(); };
}
";

    const CPP_MOTION_CPP: &str = "#include \"motion.h\"
using namespace a;
Vec Motion::at(float t) const { return Vec(); }
void Motion::draw() { at(1.0f).norm(); }
Motion& Motion::append(const Motion& m) { return *this; }
Vec& Motion::operator[](int i) { static Vec v; return v; }
int Motion::size() const { return 0; }
Motion a::make() { return Motion(); }
void Walk::draw() { Motion::draw(); step(); size(); }
void Pose::hold() { grab(); at(1); }
";

    #[test]
    fn cpp_calls_link_only_to_what_they_are_made_on() {
        let links = links_of_last(
            "cpp-recv",
            "cpp",
            &[
                ("motion.h", CPP_MOTION),
                ("motion.cpp", CPP_MOTION_CPP),
                (
                    "user.cpp",
                    "#include \"motion.h\"
struct Engine {
  a::Pool<a::Motion> motions; std::unique_ptr<a::Walk> walk; std::map<std::string, a::Walk> walks;
  a::Handle<a::Motion> current; a::MotionList list; ext::Device device;
  a::Motion& active() { return motions[0]; }
  void update();
};
void Engine::update() {
  motions[0].at(1).norm();
  motions.get(2)->append(active()).at(3);
  walk->draw(); walk->step(); walk->size(); walk.reset();
  for (auto& m : motions) m.at(2);
  for (auto& [name, w] : walks) { w.at(1); name.size(); }
  for (const auto& m : list) m.size();
  current->at(2); current.reset(); list.size(); motions.clear();
  device.size();
  walks.find(\"x\")->second.step();
  auto v = motions[0].at(1) + motions[1].at(2); v.norm();
}
using namespace a;
int main() {
  Engine e; e.active().at(1);
  Motion m = make(); m.at(1); m.draw();
  auto w = std::make_shared<Walk>(); w->at(1);
  Motion* p = new Walk(); p->size(); static_cast<Walk*>(p)->step();
  blend(m, m).at(1);
  auto at = [&](int i) { return m; }; at(3);
  np.at(3); ext::Thing t; t.at(3);
  Motion::load(\"x\").at(1); a::Motion::load(\"y\").size();
  using W = Walk; W ww; ww.step();
  if (auto* q = &m) q->at(1);
  std::string s; s.size(); s.at(0);
  std::vector<std::vector<Motion*>> rows; rows[0][1]->at(1); rows[0].size();
  unknown(m).at(1);
  size(rows);
}
",
                ),
            ],
        );
        let at = "at exact motion.cpp:Motion::at";
        let size = "size exact motion.cpp:Motion::size";
        let expected = [
            &format!("9 {at}"),
            "9 norm exact motion.h:a::Vec::norm",
            "10 active exact user.cpp:Engine::active",
            "10 append exact motion.cpp:Motion::append",
            &format!("10 {at}"),
            "10 get exact motion.h:a::Pool::get",
            "11 draw exact motion.cpp:Walk::draw",
            "11 reset external",
            &format!("11 {size}"),
            "11 step exact motion.h:a::Walk::step",
            &format!("12 {at}"),
            &format!("13 {at}"),
            "13 size external",
            &format!("14 {size}"),
            &format!("15 {at}"),
            "15 clear exact motion.h:a::Pool::clear",
            "15 reset exact motion.h:a::Handle::reset",
            "15 size external",
            "16 size external",
            "17 find external",
            "17 step exact motion.h:a::Walk::step",
            &format!("18 {at}"),
            "18 norm exact motion.h:a::Vec::norm",
            "22 active exact user.cpp:Engine::active",
            &format!("22 {at}"),
            &format!("23 {at}"),
            // `Walk` redefines it.
            "23 draw ambiguous motion.cpp:Motion::draw",
            "23 make exact motion.cpp:a::make",
            &format!("24 {at}"),
            &format!("25 {size}"),
            "25 static_cast unresolved",
            "25 step exact motion.h:a::Walk::step",
            &format!("26 {at}"),
            "26 blend exact motion.h:a::Motion::blend",
            "27 at external",
            "28 at external",
            "28 at external",
            "29 Motion::load exact motion.h:a::Motion::load",
            "29 a::Motion::load exact motion.h:a::Motion::load",
            &format!("29 {at}"),
            &format!("29 {size}"),
            "30 step exact motion.h:a::Walk::step",
            &format!("31 {at}"),
            "32 at external",
            "32 size external",
            &format!("33 {at}"),
            "33 size external",
            "34 at ambiguous motion.cpp:Motion::at",
            "34 unknown unresolved",
            "35 size external",
        ];
        assert_eq!(links, expected);
    }

    #[test]
    fn cpp_methods_belong_to_their_own_class() {
        let links = links_of_last(
            "cpp-classes",
            "cpp",
            &[
                ("motion.h", CPP_MOTION),
                ("motion.cpp", CPP_MOTION_CPP),
                (
                    "other.cpp",
                    "#include \"motion.h\"
namespace c {
class Motion { public: void at(int i); void size(); };
void Motion::at(int i) { size(); }
void go(Motion& m, a::Motion& n) { m.at(1); n.at(1); n.size(); }
struct Outer { struct Inner { void at(); }; Inner inner; Motion m; void f(); };
void Outer::f() { inner.at(); m.at(1); f(); this->f(); this->m.size(); on_end(); }
struct Button : Outer { std::function<void()> on_click; void f() { on_click(); Outer::f(); at(); inner.at(); } };
struct Leaf : ext::Node { void f() { at(1); this->at(1); } };
}
template <typename T> struct Box { T value; T& get(); void f() { value.at(1); get().at(1); } };
template <typename T> void visit(T& x) { x.at(1); }
void boxes(Box<c::Motion> b, Box<int> n, Missing::Motion m) { b.value.at(1); b.get().at(1); n.get().at(1); m.at(1); }
",
                ),
            ],
        );
        assert_eq!(
            links,
            [
                "4 size exact other.cpp:c::Motion::size",
                "5 at exact other.cpp:c::Motion::at",
                "5 at exact motion.cpp:Motion::at",
                "5 size exact motion.cpp:Motion::size",
                "7 at exact other.cpp:c::Outer::Inner::at",
                "7 at exact other.cpp:c::Motion::at",
                "7 c::Outer::f exact other.cpp:c::Outer::f",
                "7 f exact other.cpp:c::Outer::f",
                "7 on_end unresolved",
                "7 size exact other.cpp:c::Motion::size",
                "8 Outer::f exact other.cpp:c::Outer::f",
                "8 at ambiguous other.cpp:c::Motion::at",
                "8 at exact other.cpp:c::Outer::Inner::at",
                "8 on_click unresolved",
                // It may come from `ext::Node`, or be a function of its namespace.
                "9 at ambiguous other.cpp:c::Motion::at",
                "9 c::Leaf::at external",
                "11 at ambiguous other.cpp:c::Motion::at",
                "11 at ambiguous other.cpp:c::Motion::at",
                "11 get exact other.cpp:Box::get",
                "12 at ambiguous other.cpp:c::Motion::at",
                "13 at exact other.cpp:c::Motion::at",
                "13 at exact other.cpp:c::Motion::at",
                "13 at external",
                "13 at external",
                "13 get exact other.cpp:Box::get",
                "13 get exact other.cpp:Box::get",
            ]
        );
    }

    #[test]
    fn cpp_calls_do_not_reach_what_another_source_file_keeps() {
        let private = "#include \"motion.h\"
#define twice(x) ((x) * 2)
static a::Motion helper() { return a::Motion(); }
namespace { a::Motion quiet() { return a::Motion(); } }
struct Local { void at(int); void only(); };
a::Motion open_one() { return helper(); }
";
        let calls = "void uses(Local& l) {
  helper().size();
  quiet().size();
  l.only();
  twice(3);
  open_one().size();
}
";
        let user = format!("#include \"motion.h\"\n{calls}");
        let mut repo = Repo::new(
            "cpp-private",
            "cpp",
            &[
                (
                    "motion.h",
                    "namespace a { struct Motion { int size() { return 1; } }; }\n",
                ),
                ("private.cpp", private),
                ("user.cpp", &user),
            ],
        );
        assert_eq!(
            repo.links("user.cpp"),
            [
                "3 helper ambiguous private.cpp:helper",
                "3 size ambiguous motion.h:a::Motion::size",
                "4 quiet ambiguous private.cpp:quiet",
                "4 size ambiguous motion.h:a::Motion::size",
                "5 only ambiguous private.cpp:Local::only",
                "6 twice ambiguous private.cpp:twice",
                "7 open_one exact private.cpp:open_one",
                "7 size exact motion.h:a::Motion::size",
            ]
        );
        repo.write("user.cpp", &format!("#include \"private.cpp\"\n{calls}"));
        let links = repo.links("user.cpp");
        assert!(links.iter().all(|l| l.contains(" exact ")), "{links:?}");
        repo.check_against_new_index("user.cpp");
    }

    #[test]
    fn cpp_templates_and_hidden_implementations_are_followed() {
        let links = links_of_last(
            "cpp-templates",
            "cpp",
            &[
                (
                    "a.h",
                    "namespace a { struct Motion { void at(int); }; struct Walk { void at(int); }; }
struct Pimpl { void at(int); struct Impl; std::unique_ptr<Impl> impl; };
",
                ),
                (
                    "a.cpp",
                    "#include \"a.h\"
struct Pimpl::Impl { a::Motion m; void at(int); };
void Pimpl::at(int i) { impl->at(i); impl->m.at(1); }
template <typename T> struct Trait { using type = T; };
template <typename T> struct Same { using type = T; T value; };
template <typename T> struct Trait<T*> { using type = a::Motion; };
template <typename T> typename Trait<T>::type give(T t);
template <typename T> typename Same<T>::type same(T t);
void go() {
  give<a::Walk>(1).at(1);
  same<a::Walk>(1).at(1);
  Same<a::Motion> s; s.value.at(1);
}
",
                ),
            ],
        );
        assert_eq!(
            links,
            [
                "3 at exact a.cpp:Pimpl::Impl::at",
                "3 at exact a.h:a::Motion::at",
                "10 at ambiguous a.cpp:Pimpl::at",
                "10 give exact a.cpp:give",
                "11 at exact a.h:a::Walk::at",
                "11 same exact a.cpp:same",
                "12 at exact a.h:a::Motion::at",
            ]
        );
    }

    #[test]
    fn cpp_functions_that_return_a_reference_are_indexed() {
        let mut repo = Repo::new(
            "cpp-reference",
            "cpp",
            &[(
                "a.cpp",
                "struct A { int& at(int i); };
int& A::at(int i) { static int x; return x; }
A& make() { static A a; return a; }
A** twice();
void f() {
  make().at(1);
  twice();
}
",
            )],
        );
        assert_eq!(
            repo.links("a.cpp"),
            [
                "6 at exact a.cpp:A::at",
                "6 make exact a.cpp:make",
                "7 twice exact a.cpp:twice"
            ]
        );
    }

    #[test]
    fn a_cpp_class_that_changes_relinks_the_calls_that_go_through_it() {
        let user = "#include \"a.h\"
void f(Base& b, Leaf& l, Pool& p) {
  b.draw();
  l.draw();
  l.at();
  p[0].at();
  at(l);
}
";
        let base = "struct Base { virtual void draw() {} void at() {} };\n";
        let leaf = "struct Leaf : Base { void draw() override {} };\n";
        let pool = "struct Pool { Leaf& operator[](int i); };\n";
        let mut repo = Repo::new(
            "cpp-changes",
            "cpp",
            &[
                ("a.h", base),
                ("b.h", leaf),
                ("c.h", pool),
                ("d.h", "\n"),
                ("e.h", "\n"),
                ("user.cpp", user),
            ],
        );
        let links = [
            "3 draw ambiguous a.h:Base::draw",
            "4 draw exact b.h:Leaf::draw",
            "5 at exact a.h:Base::at",
            "6 at exact a.h:Base::at",
            "7 at external",
        ];
        assert_eq!(repo.links("user.cpp"), links);
        for (path, before, after, line, link) in [
            // `Leaf` no longer redefines the methods of `Base`.
            (
                "b.h",
                leaf,
                "struct Leaf : Other { void draw() override {} };\n",
                0,
                "3 draw exact a.h:Base::draw",
            ),
            (
                "c.h",
                pool,
                "struct Pool { ext::Leaf& operator[](int i); };\n",
                3,
                "6 at external",
            ),
            (
                "d.h",
                "\n",
                "struct Thing { friend void at(Leaf& l) {} };\n",
                4,
                "7 at exact d.h:Thing::at",
            ),
            (
                "a.h",
                base,
                "struct Base { void draw() {} void at() {} };\n",
                0,
                "3 draw exact a.h:Base::draw",
            ),
        ] {
            repo.write(path, after);
            assert_eq!(repo.links("user.cpp")[line], link, "{path}");
            repo.check_against_new_index("user.cpp");
            repo.write(path, before);
            assert_eq!(repo.links("user.cpp"), links, "{path}");
        }
    }

    #[test]
    fn cpp_types_that_go_round_in_circles_end() {
        let count = 40;
        let mut text =
            String::from("template <typename A, typename B> struct Pair { A a; B b; };\n");
        for i in 0..count {
            let next = (i + 1) % count;
            text += &format!(
                "using L{i} = L{next};\nusing T{} = Pair<T{i}, T{i}>;\n\
                 struct C{i} : C{next}, Pair<C{next}, C{next}> {{ C{next}& go(); C{next}* operator->(); }};\n\
                 namespace n{i} {{ using namespace n{next}; }}\n\
                 void f{i}(L{i} l, T{count} t, C{i} c) {{ l.at(); t.a.b.a.at(); c.at(); c->go().go()->at(); missing(); }}\n",
                i + 1
            );
        }
        text += "struct Lone { void at(); };\n";
        let start = std::time::Instant::now();
        let mut repo = Repo::new("cpp-loops", "cpp", &[("a.cpp", &text)]);
        repo.check_against_new_index("a.cpp");
        assert!(start.elapsed().as_secs() < 30, "{:?}", start.elapsed());
    }

    #[test]
    fn js_calls_link_only_to_what_they_are_made_on() {
        let links = links_of_last(
            "js-recv",
            "js",
            &[
                (
                    "src/motion.js",
                    "class Base { at() {} only() {} }
export class Motion extends Base {
    #turn = 0;
    constructor() { super(); this.cache = new Pool(); this.items = [new Motion()]; }
    at() {}
    get next() { return new Motion(); }
    static make() { return new Motion(); }
}
export class Pool { at() {} get() {} }
export const pools = new Map([['a', new Pool()]]);
export default function build() { return { motion: Motion.make(), run() {}, build }; }
",
                ),
                (
                    "src/index.js",
                    "export * from './motion.js';\nexport { default as start } from './motion.js';\n",
                ),
                (
                    "src/use.js",
                    "import np, { where } from 'numpy';
import build, { Motion, Pool as Tank } from './motion.js';
import * as all from './index.js';
class Fast extends Motion {
    go() { this.at(); this.only(); super.at(); this.cache.at(); this.missing(); }
}
export function use(unknown, { part }, motion = new Motion()) {
    np.add.at(); where().at();
    [1].at(0); 'a'.at(0); document.at(); new Map().get('a');
    unknown.at(); part.at();
    motion.cache.at();
    motion.next.at();
    for (const m of motion.items) m.at();
    motion.items.forEach(m => m.cache.at());
    motion.items.map(m => m.cache).at(0);
    const tank = new Tank(); tank.at(); tank?.at();
    const { cache, items: [first] } = motion; cache.at(); first.at();
    build().motion.at();
    build().run();
    build().build();
    all.start(); all.Motion.make().at(); all.missing();
    const local = () => new Tank(); local().at(); local();
    function inner() { return motion; } inner().at();
    let later; later = new Tank(); later.at();
    (motion ?? null).at(); (unknown || motion).at();
    let either = unknown ? new Motion() : new Tank(); either.at();
    fetch('a'); at();
    motion.at.call(motion); const bound = tank.at.bind(tank); bound();
}
async function wait() {
    const load = async () => new Tank();
    (await load()).at(); load().then(t => t.at()); load().at();
    const module = await import('./motion.js'); module.Motion.make().at();
}
",
                ),
            ],
        );
        assert_eq!(
            links,
            [
                "5 Fast::at exact src/motion.js:Motion::at",
                "5 Fast::missing unresolved",
                "5 Fast::only exact src/motion.js:Base::only",
                "5 at exact src/motion.js:Motion::at",
                "5 at exact src/motion.js:Pool::at",
                "7 Motion exact src/motion.js:Motion",
                "8 at external",
                "8 at external",
                "8 where external",
                "9 at external",
                "9 at external",
                "10 at ambiguous src/motion.js:Base::at",
                "11 at exact src/motion.js:Pool::at",
                "12 at exact src/motion.js:Motion::at",
                "13 at exact src/motion.js:Motion::at",
                "14 at exact src/motion.js:Pool::at",
                "15 at external",
                "16 Tank exact src/motion.js:Pool",
                "16 at exact src/motion.js:Pool::at",
                "17 at exact src/motion.js:Pool::at",
                "17 at exact src/motion.js:Motion::at",
                "18 at exact src/motion.js:Motion::at",
                "18 build exact src/motion.js:build",
                "19 build exact src/motion.js:build",
                "19 run unresolved",
                "20 build exact src/motion.js:build",
                "20 build exact src/motion.js:build",
                "21 at exact src/motion.js:Motion::at",
                "21 make exact src/motion.js:Motion::make",
                "21 missing unresolved",
                "21 start exact src/motion.js:build",
                "22 Tank exact src/motion.js:Pool",
                "22 at exact src/motion.js:Pool::at",
                "22 local unresolved",
                "23 at exact src/motion.js:Motion::at",
                "23 inner exact src/use.js:inner",
                "24 Tank exact src/motion.js:Pool",
                "24 at exact src/motion.js:Pool::at",
                "25 at exact src/motion.js:Motion::at",
                "25 at ambiguous src/motion.js:Base::at",
                "26 Motion exact src/motion.js:Motion",
                "26 Tank exact src/motion.js:Pool",
                "26 at ambiguous src/motion.js:Motion::at",
                "27 at external",
                "27 fetch external",
                "28 bound exact src/motion.js:Pool::at",
                "31 Tank exact src/motion.js:Pool",
                "32 at exact src/motion.js:Pool::at",
                "32 at exact src/motion.js:Pool::at",
                "32 at external",
                "32 load unresolved",
                "33 at exact src/motion.js:Motion::at",
                "33 make exact src/motion.js:Motion::make",
            ]
        );
    }

    #[test]
    fn js_methods_that_a_derived_class_defines_again_are_uncertain() {
        let links = links_of_last(
            "js-virtual",
            "js",
            &[
                (
                    "base.js",
                    "export class Base { draw() {} #at() {} go() { this.draw(); this.#at(); } }\n",
                ),
                (
                    "leaf.js",
                    "import { Base } from './base';\nimport { Out } from 'out';
class Leaf extends Base { draw() { super.draw(); } #at() {} }
class Other extends Out { draw() {} go() { this.draw(); this.missing(); super.on().draw(); } }
function go(base = new Base(), leaf = new Leaf()) { base.draw(); leaf.draw(); leaf.go(); }
",
                ),
            ],
        );
        assert_eq!(
            links,
            [
                "3 draw exact base.js:Base::draw",
                "4 Other::draw exact leaf.js:Other::draw",
                "4 Other::missing external",
                "4 draw ambiguous leaf.js:Leaf::draw",
                "4 on external",
                "5 Base exact base.js:Base",
                "5 Leaf exact leaf.js:Leaf",
                "5 draw ambiguous base.js:Base::draw",
                "5 draw exact leaf.js:Leaf::draw",
                "5 go exact base.js:Base::go",
            ]
        );
    }

    #[test]
    fn js_modules_are_followed_in_every_style() {
        let motion = "class Motion { at() {} }\nfunction make() { return new Motion(); }\n";
        let common = format!("{motion}module.exports = Motion;\nmodule.exports.make = make;\n");
        let names = format!("{motion}module.exports = {{ Motion, make, other: 1 }};\n");
        let exports = format!(
            "{motion}exports.make = make;\nexports.build = function () {{ return new Motion(); }};\n"
        );
        let links = links_of_last(
            "js-modules",
            "js",
            &[
                ("common.js", &common),
                ("names.js", &names),
                ("exports.cjs", &exports),
                ("own/util.js", "export function make() {}\n"),
                ("own/src/lib/math.js", "export const add = (a) => a;\n"),
                (
                    "own/jsconfig.json",
                    "{ \"compilerOptions\": { \"paths\": { \"@/*\": [\"./*\"] } } } // end",
                ),
                (
                    "tool/package.json",
                    "{ \"name\": \"@me/tool\", \"main\": \"dist/main.js\", \"dependencies\": { \"make\": \"1\" } }",
                ),
                (
                    "tool/src/main.js",
                    "export default class Tool { at() {} }\n",
                ),
                (
                    "own/use.js",
                    "const Motion = require('../common');
const { make } = require('../common.js');
const names = require('../names');
const { build, make: other } = require('../exports.cjs');
import { make as own } from '@/util';
import { add } from '$lib/math.js';
import Tool from '@me/tool';
import make2 from 'make';
import { make as lost } from '@/lost';
import { make as gone } from './gone.js';
import { make as node } from 'node:make';
new Motion().at(); Motion.make().at();
make().at();
names.make().at(); new names.Motion(); names.other();
build().at(); other().at();
own(); add(1); new Tool().at();
make2(); node(); node().at();
lost(); gone();
require('../names').make();
names.missing();
",
                ),
            ],
        );
        assert_eq!(
            links,
            [
                "12 Motion exact common.js:Motion",
                "12 at exact common.js:Motion::at",
                "12 at exact common.js:Motion::at",
                "12 make exact common.js:make",
                "13 at exact common.js:Motion::at",
                "13 make exact common.js:make",
                "14 Motion exact names.js:Motion",
                "14 at exact names.js:Motion::at",
                "14 make exact names.js:make",
                "14 other external",
                "15 at exact exports.cjs:Motion::at",
                "15 at exact exports.cjs:Motion::at",
                "15 build exact exports.cjs:build",
                "15 other exact exports.cjs:make",
                "16 Tool exact tool/src/main.js:Tool",
                "16 add exact own/src/lib/math.js:add",
                "16 at exact tool/src/main.js:Tool::at",
                "16 own exact own/util.js:make",
                "17 at external",
                "17 make2 external",
                "17 node external",
                "18 gone unresolved",
                "18 lost unresolved",
                "19 make exact names.js:make",
                "20 missing unresolved",
            ]
        );
    }

    #[test]
    fn js_files_that_are_not_modules_share_their_names() {
        let links = links_of_last(
            "js-scripts",
            "js",
            &[
                (
                    "motion.js",
                    "function Motion() { this.cache = new Pool(); }
Motion.prototype.at = function () { this.cache.at(); this.go(); };
Motion.prototype.go = function () {};
var motion = new Motion();
(function () { window.shared = { at: help }; function help() {} })();
",
                ),
                ("pool.js", "class Pool { at() {} }\n"),
                (
                    "module.js",
                    "export function hidden() {}\nexport class Hidden { at() {} }\n",
                ),
                (
                    "page.js",
                    "motion.cache.at(); motion.at();
new Pool().at(); shared.at(); window.shared.at();
hidden(); new Hidden().at();
/** @param {Pool} pool  @param {Hidden} other  @param {Lost} lost */
function go(pool, other, lost) { pool.at(); other.at(); lost.at(); }
/** @type {Map<string, Hidden>} */
const all = make();
all.get('a').at();
",
                ),
            ],
        );
        assert_eq!(
            links,
            [
                "1 at exact pool.js:Pool::at",
                "1 at unresolved",
                "2 Pool exact pool.js:Pool",
                "2 at exact pool.js:Pool::at",
                "2 at exact motion.js:help",
                "2 at exact motion.js:help",
                "3 Hidden ambiguous module.js:Hidden",
                "3 at external",
                "3 hidden ambiguous module.js:hidden",
                "5 at exact pool.js:Pool::at",
                "5 at exact module.js:Hidden::at",
                "5 at ambiguous module.js:Hidden::at",
                "7 make external",
                "8 at exact module.js:Hidden::at",
            ]
        );
    }

    #[test]
    fn js_changes_elsewhere_change_the_links() {
        let motion = "export class Motion { constructor() { this.cache = new Pool(); } at() {} }
export class Pool { at() {} }
";
        let index = "export * from './motion.js';\n";
        let files = [
            ("motion.js", motion),
            ("index.js", index),
            ("leaf.js", "\n"),
            ("script.js", "\n"),
            (
                "user.js",
                "import { Motion } from './index.js';
import { Motion as Other } from 'tool';
const motion = new Motion();
motion.at();
motion.cache.at();
new Other().at();
shared.at();
",
            ),
        ];
        let mut repo = Repo::new("js-changes", "js", &files);
        let links = repo.links("user.js");
        assert_eq!(
            links,
            [
                "3 Motion exact motion.js:Motion",
                "4 at exact motion.js:Motion::at",
                "5 at exact motion.js:Pool::at",
                "6 Other external",
                "6 at external",
                "7 at external",
            ]
        );
        for (path, before, after, line, link) in [
            // The type of a field.
            (
                "motion.js",
                motion,
                "export class Motion { constructor() { this.cache = new Map(); } at() {} }\nexport class Pool { at() {} }\n",
                2,
                "5 at external",
            ),
            // Another class behind the same import.
            (
                "index.js",
                index,
                "export { Pool as Motion } from './motion.js';\n",
                1,
                "4 at exact motion.js:Pool::at",
            ),
            // A class that defines the method again.
            (
                "leaf.js",
                "\n",
                "import { Motion } from './motion.js';\nclass Leaf extends Motion { at() {} }\n",
                1,
                "4 at ambiguous motion.js:Motion::at",
            ),
            // A name for every file.
            (
                "script.js",
                "\n",
                "class Shared { at() {} }\nvar shared = new Shared();\n",
                5,
                "7 at exact script.js:Shared::at",
            ),
        ] {
            repo.write(path, after);
            assert_eq!(repo.links("user.js")[line], link, "{path}");
            repo.check_against_new_index("user.js");
            repo.write(path, before);
            assert_eq!(repo.links("user.js"), links, "{path}");
        }
        // A file and a manifest that give a place to `tool`.
        repo.write("tool/main.js", "export class Motion { at() {} }\n");
        repo.check_against_new_index("user.js");
        repo.write(
            "tool/package.json",
            "{ \"name\": \"tool\", \"main\": \"main.js\" }",
        );
        assert_eq!(
            repo.links("user.js")[4],
            "6 at exact tool/main.js:Motion::at"
        );
        repo.check_against_new_index("user.js");
        repo.remove("tool/main.js");
        assert_eq!(
            repo.links("user.js")[4],
            "6 at ambiguous motion.js:Motion::at"
        );
        repo.check_against_new_index("user.js");
    }

    #[test]
    fn ts_calls_link_only_to_what_they_are_made_on() {
        let links = links_of_last(
            "ts-recv",
            "ts",
            &[
                (
                    "src/motion.ts",
                    "export interface Movable { at(): void; next?: Movable }
export class Pool<T = unknown> {
    items: T[] = [];
    constructor(private readonly first: T) { this.first; }
    at(): T { return this.first; }
    each(run: (item: T, pool: this) => void): void {}
}
export class Motion {
    static readonly zero = new Motion();
    constructor(public pool: Pool<Tank>) {}
    at(): this { return this; }
    get later(): Promise<Motion> { return Promise.resolve(this); }
}
export class Tank { at(): void {} }
export type Maybe<T> = T | null | undefined;
export type Pair = readonly [Motion, Tank];
export enum Way { Up, Down }
export namespace Geo { export class Point { at(): void {} } }
export function over(a: string): Motion;
export function over(a: number): Tank;
export function over(a: any): any { return a; }
export function same<T extends Movable>(item: T): T { return item; }
",
                ),
                (
                    "src/index.ts",
                    "export * from './motion';\nexport type { Tank as Held } from './motion';\n",
                ),
                (
                    "src/use.ts",
                    "import { Geo, Motion, over, same, Way, type Maybe, type Movable } from './motion';
import type { Held, Pair } from '.';
import { Buffer } from 'buffer';
function a(motion: Motion, any: any, list: number[], bytes: Buffer, one: Movable) {
    motion.at().at();
    any.at(); list.at(0); bytes.at(0); 'text'.at(0);
    one.at(); one.next?.at();
    motion.pool.at().at();
    motion.pool.items[0].at();
    motion.pool.each((tank, pool) => { tank.at(); pool.at(); });
}
async function b(motion: Maybe<Motion>, held: Held, pair: Pair, both: Movable & { held: Held }) {
    motion?.at(); motion!.at(); held.at();
    pair[0].at(); pair[1].at();
    const [first, second] = pair;
    first.at(); second.at();
    both.held.at(); both.at();
    (await motion!.later).at();
    Motion.zero.at(); new Geo.Point().at();
    Way.Up.at();
}
function c<T extends Movable>(item: T, unknown: unknown, other: string | Held) {
    item.at(); same(item).at(); same<Motion>(null!).at();
    over('a').at();
    (unknown as Held).at(); (<Motion>unknown).at(); (unknown satisfies unknown).at();
    if (typeof other !== 'string') other.at();
}
abstract class Shape<T extends Movable, U> {
    constructor(protected item: T, private readonly tank: Held, public free: U) {}
    abstract at(): void;
    go(this: Shape<T, U>) { this.at(); this.item.at(); this.tank.at(); this.free.at(); }
    static of(shape: Shape<Motion, Held>) { shape.item.at(); shape.free.at(); }
}
",
                ),
            ],
        );
        assert_eq!(
            links,
            [
                "5 at exact src/motion.ts:Motion::at",
                "5 at exact src/motion.ts:Motion::at",
                "6 at ambiguous src/use.ts:Shape::at",
                "6 at external",
                "6 at external",
                "6 at external",
                "7 at exact src/motion.ts:Movable::at",
                "7 at exact src/motion.ts:Movable::at",
                "8 at exact src/motion.ts:Tank::at",
                "8 at exact src/motion.ts:Pool::at",
                "9 at exact src/motion.ts:Tank::at",
                "10 at exact src/motion.ts:Tank::at",
                "10 at exact src/motion.ts:Pool::at",
                "10 each exact src/motion.ts:Pool::each",
                "13 at exact src/motion.ts:Motion::at",
                "13 at exact src/motion.ts:Tank::at",
                "14 at exact src/motion.ts:Motion::at",
                "14 at exact src/motion.ts:Tank::at",
                "16 at exact src/motion.ts:Motion::at",
                "16 at exact src/motion.ts:Tank::at",
                "17 at exact src/motion.ts:Tank::at",
                "17 at exact src/motion.ts:Movable::at",
                "18 at exact src/motion.ts:Motion::at",
                "19 Point exact src/motion.ts:Geo::Point",
                "19 at exact src/motion.ts:Motion::at",
                "19 at exact src/motion.ts:Geo::Point::at",
                "20 at ambiguous src/use.ts:Shape::at",
                "23 at exact src/motion.ts:Movable::at",
                "23 at ambiguous src/use.ts:Shape::at",
                "23 at exact src/motion.ts:Motion::at",
                "23 same exact src/motion.ts:same",
                "24 at ambiguous src/motion.ts:Motion::at",
                "24 over exact src/motion.ts:over",
                "25 at exact src/motion.ts:Tank::at",
                "25 at exact src/motion.ts:Motion::at",
                "25 at ambiguous src/use.ts:Shape::at",
                "26 at exact src/motion.ts:Tank::at",
                "31 Shape::at exact src/use.ts:Shape::at",
                "31 at exact src/motion.ts:Movable::at",
                "31 at exact src/motion.ts:Tank::at",
                "31 at ambiguous src/use.ts:Shape::at",
                "32 at exact src/motion.ts:Motion::at",
                "32 at exact src/motion.ts:Tank::at",
            ]
        );
    }

    #[test]
    fn ts_functions_know_what_they_receive_from_where_they_are_given() {
        let links = links_of_last(
            "ts-given",
            "ts",
            &[
                (
                    "core.ts",
                    "export class Motion { at() {} }
export class Tank { at() {} }
export type Step<T> = (item: T, count: number) => void;
export interface Options<T> { on?: Step<T>; steps: { readonly [name: string]: Step<Tank> } }
export function define<T>(options: Options<T>, last?: Step<Motion>): Options<T> { return options; }
export class Runner { constructor(run: (motion: Motion) => void) {} }
declare global {
    interface Window { motion: Motion; make(): Tank }
    var shared: Tank;
    function build(): Motion;
}
",
                ),
                (
                    "use.ts",
                    "import { define, Runner, type Options, type Step, type Tank } from './core';
import { outside } from 'outside';
define<Tank>({ steps: { a(tank, count) { tank.at(); count.at(); }, 'b': tank => tank.at() } });
define({ steps: {} }, function (motion) { motion.at(); });
new Runner(motion => motion.at());
const step: Step<Tank> = (tank) => { tank.at(); };
const options: Options<Runner> = { steps: { a: tank => tank.at() }, on(runner) { runner.at(); } };
const list = { a: (tank) => tank.at() } satisfies Options<Tank>['steps'];
outside(motion => motion.at());
window.motion.at(); window.make().at();
shared.at(); build().at();
",
                ),
            ],
        );
        assert_eq!(
            links,
            [
                "3 at exact core.ts:Tank::at",
                "3 at external",
                "3 at exact core.ts:Tank::at",
                "3 define exact core.ts:define",
                "4 at exact core.ts:Motion::at",
                "4 define exact core.ts:define",
                "5 Runner exact core.ts:Runner",
                "5 at exact core.ts:Motion::at",
                "6 at exact core.ts:Tank::at",
                "7 at exact core.ts:Tank::at",
                "7 at ambiguous core.ts:Motion::at",
                "8 at exact core.ts:Tank::at",
                "9 at ambiguous core.ts:Motion::at",
                "9 outside external",
                "10 at exact core.ts:Motion::at",
                "10 at exact core.ts:Tank::at",
                "11 at exact core.ts:Tank::at",
                "11 at exact core.ts:Motion::at",
                "11 build exact core.ts:build",
            ]
        );
    }

    #[test]
    fn ts_classes_keep_their_base_when_its_arguments_lead_back_to_them() {
        let links = links_of_last(
            "ts-base",
            "ts",
            &[
                (
                    "base.ts",
                    "export abstract class Base<Out, In = Out> {
    _out!: Out;
    read(input: In): Out { return this._out; }
    at() {}
}
export type OutOf<T extends Base<any>> = T['_out'];
",
                ),
                (
                    "list.ts",
                    "import { Base, type OutOf } from './base';
export class List<T extends Base<any>> extends Base<OutOf<List<T>>, OutOf<T>[]> {
    constructor(private item: T) { super(); this.at(); this.item.at(); this.item.missing(); }
    go(other: List<List<T>>) { this.read(null!); other.at(); other.item.at(); super.at(); }
}
",
                ),
            ],
        );
        assert_eq!(
            links,
            [
                "3 List::at exact base.ts:Base::at",
                "3 at exact base.ts:Base::at",
                "3 missing unresolved",
                "4 List::read exact base.ts:Base::read",
                "4 at exact base.ts:Base::at",
                "4 at exact base.ts:Base::at",
                "4 at exact base.ts:Base::at",
            ]
        );
    }

    #[test]
    fn js_values_that_go_round_in_circles_end() {
        let count = 60;
        let mut text = String::new();
        for i in 0..count {
            let (next, other) = ((i + 1) % count, (i + 7) % count);
            text += &format!(
                "function f{i}() {{ return f{next}().x || f{other}() || f{next}(); }}\n\
                 class C{i} extends C{next} {{ go() {{ return this.go().go(); }} }}\n\
                 let v{i} = v{next}; v{i} = v{other}; f{i}().at(); v{i}.at(); new C{i}().go().at();\n"
            );
        }
        text += "class Lone { at() {} }\n";
        for i in 0..2000 {
            text += &format!("let w{i} = w{}; w{i}.at();\n", i + 1);
        }
        let start = std::time::Instant::now();
        let mut repo = Repo::new("js-loops", "js", &[("a.js", &text)]);
        repo.check_against_new_index("a.js");
        assert!(start.elapsed().as_secs() < 30, "{:?}", start.elapsed());
    }
}
