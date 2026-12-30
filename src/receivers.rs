//! Links a method call using what is known of the object it is made on (see
//! `ExtractedEdge::receiver`): follows types from one declaration to the next, across files.
//! Python has its own rules, in `db.rs`.

use std::cell::{OnceCell, RefCell};
use std::collections::{HashMap, HashSet};

use anyhow::Result;
use rusqlite::{Connection, OptionalExtension, Statement, params};

use crate::db::{parent_dir, resolve_relative_path, zig_module_name_for_path};
use crate::extract::receiver::{is_generic, join};
use crate::model::Confidence;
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
    symbol_stmt: RefCell<Statement<'a>>,
    file_by_path: &'a HashMap<String, i64>,
    /// Path and language.
    file_info: &'a HashMap<i64, (String, String)>,
    known: RefCell<HashMap<(i64, String), Target>>,
    /// Package name -> `(file that declares it, type)`.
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
        Ok(Self {
            conn,
            type_stmt: RefCell::new(
                conn.prepare("SELECT type FROM types WHERE file_id = ?1 AND name = ?2")?,
            ),
            symbol_stmt: RefCell::new(conn.prepare(
                "SELECT id, 2 * is_declaration + (kind = 'fn') FROM symbols
                 WHERE file_id = ?1 AND qualified_name = ?2 ORDER BY 2, 1",
            )?),
            file_by_path,
            file_info,
            known: RefCell::new(HashMap::new()),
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
                    let home_path = self.file_info.get(&home).map_or("", |(path, _)| path);
                    self.file_by_path
                        .get(&resolve_relative_path(home_path, import))
                        .copied()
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
            let _ = self.packages.set(self.load_packages()?);
        }
        let path_of = |file: i64| {
            self.file_info
                .get(&file)
                .map_or("", |(path, _)| path.as_str())
        };
        let declared = self
            .packages
            .get()
            .and_then(|p| p.get(name))
            .map_or(&[][..], |d| d);
        // The closest `build.zig` first: the one of the folder that holds this file.
        let closest = declared
            .iter()
            .filter(|(file, _)| is_inside(path_of(home), parent_dir(path_of(*file))))
            .max_by_key(|(file, _)| parent_dir(path_of(*file)).len());
        match (closest, declared) {
            (Some((file, ty)), _) | (None, [(file, ty)]) => self.eval(*file, ty, steps - 1),
            (None, []) if !self.path_names().contains(name) => Ok(Target::EXTERNAL),
            _ => Ok(Target::Unknown),
        }
    }

    fn load_packages(&self) -> Result<HashMap<String, Vec<(i64, String)>>> {
        let mut packages: HashMap<String, Vec<(i64, String)>> = HashMap::new();
        let mut stmt = self.conn.prepare(
            "SELECT substr(name, 2), file_id, type FROM types WHERE name >= '%' AND name < '&'
             ORDER BY file_id, name",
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
            if is_changed && let Some(last) = names_in(name).last() {
                changed.insert(last.to_string());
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
}
