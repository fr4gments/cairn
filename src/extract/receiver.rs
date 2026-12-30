//! What a method is called on, as far as one file can tell. Shared by the typed languages.

use std::collections::HashMap;

/// Longest description kept for a receiver.
const MAX_RECEIVER_CHARS: usize = 160;
/// How many declarations of one name are examined before giving up.
const MAX_SAME_NAME_LOOKUPS: usize = 256;

/// Static knowledge about an expression. A path names a declaration, then what is reached from
/// it: `Motion`, `../chunk.zig::Chunk`, `Motion::init()::cache`.
#[derive(Debug, Clone, PartialEq)]
pub enum Known {
    Nothing,
    /// Something of an imported package, which may or may not be in the repository.
    Package(String),
    /// Something of the repository.
    Path(String),
}

/// An expression: what is known of it, and whether it names a type or module (`Motion`) rather
/// than a value (`motion`).
#[derive(Debug, Clone, PartialEq)]
pub struct Expr {
    pub known: Known,
    pub is_type: bool,
}

impl Expr {
    pub const UNKNOWN: Self = Self {
        known: Known::Nothing,
        is_type: false,
    };

    pub fn value(known: Known) -> Self {
        Self {
            known,
            is_type: false,
        }
    }

    pub fn of_type(known: Known) -> Self {
        Self {
            known,
            is_type: true,
        }
    }

    pub fn into_value(self) -> Self {
        Self::value(self.known)
    }

    /// `segment` reached from this expression: a member, or `name()` for what a call returns.
    pub fn then(&self, segment: &str, is_type: bool) -> Self {
        let known = match &self.known {
            Known::Path(path) => Known::Path(join(path, segment)),
            Known::Package(path) => Known::Package(join(path, segment)),
            Known::Nothing => return Self::UNKNOWN,
        };
        Self { known, is_type }
    }

    /// As stored in `ExtractedEdge::receiver` and `ExtractedFile::types`. `None` when nothing is
    /// known.
    pub fn describe(&self) -> Option<String> {
        match &self.known {
            Known::Package(path) if path.len() <= MAX_RECEIVER_CHARS => Some(format!("%{path}")),
            Known::Path(path) if path.len() <= MAX_RECEIVER_CHARS => Some(format!("@{path}")),
            _ => None,
        }
    }

    pub fn receiver(&self) -> String {
        self.describe().unwrap_or_else(|| "?".to_string())
    }
}

/// A type inside standard containers, each written as one character (`rust_std`).
#[derive(Debug, Clone, PartialEq)]
pub struct Ty {
    pub wraps: String,
    pub known: Known,
}

impl Ty {
    pub const UNKNOWN: Self = Self {
        wraps: String::new(),
        known: Known::Nothing,
    };

    pub fn path(path: impl Into<String>) -> Self {
        Self {
            wraps: String::new(),
            known: Known::Path(path.into()),
        }
    }

    pub fn package(path: impl Into<String>) -> Self {
        Self {
            wraps: String::new(),
            known: Known::Package(path.into()),
        }
    }

    pub fn is_unknown(&self) -> bool {
        self.wraps.is_empty() && self.known == Known::Nothing
    }

    /// This type inside one more container.
    pub fn inside(mut self, wrap: &str) -> Self {
        self.wraps.insert_str(0, wrap);
        self
    }

    /// `segment` reached from a type that has no container around it.
    pub fn then(&self, segment: &str) -> Self {
        match &self.known {
            _ if !self.wraps.is_empty() => Self::UNKNOWN,
            Known::Path(path) => Self::path(join(path, segment)),
            Known::Package(path) => Self::package(join(path, segment)),
            Known::Nothing => Self::UNKNOWN,
        }
    }

    /// As stored in `ExtractedEdge::receiver` and `ExtractedFile::types`: the containers, then
    /// the path, or `?` for a container of something unknown. `None` when nothing is known.
    pub fn describe(&self) -> Option<String> {
        let (kind, path) = match &self.known {
            Known::Path(path) => ("@", path.as_str()),
            Known::Package(path) => ("%", path.as_str()),
            Known::Nothing if self.wraps.is_empty() => return None,
            Known::Nothing => ("?", ""),
        };
        let is_short = self.wraps.len() + path.len() <= MAX_RECEIVER_CHARS;
        is_short.then(|| format!("{}{kind}{path}", self.wraps))
    }

    pub fn receiver(&self) -> String {
        self.describe().unwrap_or_else(|| "?".to_string())
    }
}

pub fn join(container: &str, name: &str) -> String {
    if container.is_empty() {
        name.to_string()
    } else {
        format!("{container}::{name}")
    }
}

/// True when a path goes through a type made from other ones, like `std::ArrayList()`: what comes
/// out of it may be of any type.
pub fn is_generic(path: &str) -> bool {
    path.split("::")
        .any(|s| s.ends_with("()") && s.starts_with(|c: char| c.is_ascii_uppercase()))
}

struct Decl<D> {
    from: usize,
    to: usize,
    def: D,
}

/// Declarations of a file, each visible in a byte range.
pub struct Decls<D> {
    by_name: HashMap<String, Vec<Decl<D>>>,
}

impl<D> Decls<D> {
    pub fn new() -> Self {
        Self {
            by_name: HashMap::new(),
        }
    }

    pub fn add(&mut self, name: &str, from: usize, to: usize, def: D) {
        self.by_name
            .entry(name.to_string())
            .or_default()
            .push(Decl { from, to, def });
    }

    /// To call once every declaration is known, before the first `get`.
    pub fn sort(&mut self) {
        for decls in self.by_name.values_mut() {
            decls.sort_by_key(|d| d.from);
        }
    }

    /// Innermost declaration of `name` visible at `pos`.
    pub fn get(&self, name: &str, pos: usize) -> Option<&D> {
        self.find(name, pos, |_| true)
    }

    /// Same as `get`, among the declarations that `accepts` keeps.
    pub fn find(&self, name: &str, pos: usize, accepts: impl Fn(&D) -> bool) -> Option<&D> {
        let decls = self.by_name.get(name)?;
        let end = decls.partition_point(|d| d.from <= pos);
        decls[..end]
            .iter()
            .rev()
            .take(MAX_SAME_NAME_LOOKUPS)
            .find(|d| pos < d.to && accepts(&d.def))
            .map(|d| &d.def)
    }

    /// Same as `get`, to change the declaration.
    pub fn get_mut(&mut self, name: &str, pos: usize) -> Option<&mut D> {
        let decls = self.by_name.get_mut(name)?;
        let end = decls.partition_point(|d| d.from <= pos);
        decls[..end]
            .iter_mut()
            .rev()
            .take(MAX_SAME_NAME_LOOKUPS)
            .find(|d| pos < d.to)
            .map(|d| &mut d.def)
    }

    /// Declaration of `name` whose visibility starts at `from`: a member of the container that
    /// starts there.
    pub fn member(&self, name: &str, from: usize) -> Option<&D> {
        let decls = self.by_name.get(name)?;
        let start = decls.partition_point(|d| d.from < from);
        decls.get(start).filter(|d| d.from == from).map(|d| &d.def)
    }
}
