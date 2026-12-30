use serde::{Deserialize, Serialize};

pub const SUPPORTED_EXTENSIONS: &[&str] = &[
    "rs", "wgsl", "py", "pyi", "cpp", "cc", "cxx", "c++", "hpp", "hh", "hxx", "h++", "h", "ipp",
    "tpp", "inl", "js", "mjs", "cjs", "jsx", "ts", "mts", "cts", "tsx", "zig", "glsl", "vert",
    "frag", "comp", "geom", "tesc", "tese", "vsh", "fsh", "gsh", "rgen", "rmiss", "rchit", "rahit",
    "rint", "rcall",
];

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Language {
    Rust,
    Wgsl,
    Glsl,
    Python,
    Cpp,
    JavaScript,
    TypeScript,
    Zig,
}

impl Language {
    pub fn as_str(&self) -> &'static str {
        match self {
            Language::Rust => "rust",
            Language::Wgsl => "wgsl",
            Language::Glsl => "glsl",
            Language::Python => "python",
            Language::Cpp => "cpp",
            Language::JavaScript => "javascript",
            Language::TypeScript => "typescript",
            Language::Zig => "zig",
        }
    }

    pub fn from_extension(ext: &str) -> Option<Self> {
        match ext.to_ascii_lowercase().as_str() {
            "rs" => Some(Language::Rust),
            "wgsl" => Some(Language::Wgsl),
            "glsl" | "vert" | "frag" | "comp" | "geom" | "tesc" | "tese" | "vsh" | "fsh"
            | "gsh" | "rgen" | "rmiss" | "rchit" | "rahit" | "rint" | "rcall" => {
                Some(Language::Glsl)
            }
            "py" | "pyi" => Some(Language::Python),
            "cpp" | "cc" | "cxx" | "c++" | "hpp" | "hh" | "hxx" | "h++" | "h" | "ipp" | "tpp"
            | "inl" => Some(Language::Cpp),
            "js" | "mjs" | "cjs" | "jsx" => Some(Language::JavaScript),
            "ts" | "mts" | "cts" | "tsx" => Some(Language::TypeScript),
            "zig" => Some(Language::Zig),
            _ => None,
        }
    }

    pub fn from_str_loose(s: &str) -> Option<Self> {
        match s.to_ascii_lowercase().as_str() {
            "rs" | "rust" => Some(Language::Rust),
            "wgsl" | "shader" => Some(Language::Wgsl),
            "glsl" | "vert" | "frag" | "comp" | "geom" | "tesc" | "tese" | "vsh" | "fsh"
            | "gsh" => Some(Language::Glsl),
            "py" | "python" | "pyi" => Some(Language::Python),
            "cpp" | "c++" | "cxx" | "cc" | "hpp" | "hh" | "hxx" | "h" => Some(Language::Cpp),
            "js" | "javascript" | "mjs" | "cjs" | "jsx" => Some(Language::JavaScript),
            "ts" | "typescript" | "mts" | "cts" | "tsx" => Some(Language::TypeScript),
            "zig" => Some(Language::Zig),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SymbolKind {
    Function,
    Method,
    ShaderStage,
    Struct,
    Class,
    Interface,
    Enum,
    Trait,
    Impl,
    TypeAlias,
    Const,
    Static,
    Binding,
    Module,
    Macro,
}

impl SymbolKind {
    pub fn as_str(&self) -> &'static str {
        match self {
            SymbolKind::Function => "fn",
            SymbolKind::Method => "method",
            SymbolKind::ShaderStage => "shader",
            SymbolKind::Struct => "struct",
            SymbolKind::Class => "class",
            SymbolKind::Interface => "interface",
            SymbolKind::Enum => "enum",
            SymbolKind::Trait => "trait",
            SymbolKind::Impl => "impl",
            SymbolKind::TypeAlias => "type",
            SymbolKind::Const => "const",
            SymbolKind::Static => "static",
            SymbolKind::Binding => "binding",
            SymbolKind::Module => "mod",
            SymbolKind::Macro => "macro",
        }
    }

    pub fn from_str_loose(s: &str) -> Option<Self> {
        match s.to_ascii_lowercase().as_str() {
            "fn" | "function" => Some(SymbolKind::Function),
            "method" => Some(SymbolKind::Method),
            "shader" | "shader_stage" => Some(SymbolKind::ShaderStage),
            "struct" => Some(SymbolKind::Struct),
            "class" => Some(SymbolKind::Class),
            "interface" | "iface" => Some(SymbolKind::Interface),
            "enum" => Some(SymbolKind::Enum),
            "trait" => Some(SymbolKind::Trait),
            "impl" => Some(SymbolKind::Impl),
            "type" | "type_alias" => Some(SymbolKind::TypeAlias),
            "const" => Some(SymbolKind::Const),
            "static" => Some(SymbolKind::Static),
            "binding" => Some(SymbolKind::Binding),
            "mod" | "module" => Some(SymbolKind::Module),
            "macro" => Some(SymbolKind::Macro),
            _ => None,
        }
    }

    pub fn from_str_db(s: &str) -> Self {
        Self::from_str_loose(s).unwrap_or(SymbolKind::Function)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum EdgeKind {
    Calls,
    Imports,
    IncludesFile,
    UsesType,
    ReadsUniform,
}

impl EdgeKind {
    pub fn as_str(&self) -> &'static str {
        match self {
            EdgeKind::Calls => "calls",
            EdgeKind::Imports => "imports",
            EdgeKind::IncludesFile => "includes_file",
            EdgeKind::UsesType => "uses_type",
            EdgeKind::ReadsUniform => "reads_uniform",
        }
    }

    pub fn from_str_db(s: &str) -> Self {
        match s {
            "calls" => EdgeKind::Calls,
            "imports" => EdgeKind::Imports,
            "includes_file" => EdgeKind::IncludesFile,
            "uses_type" => EdgeKind::UsesType,
            "reads_uniform" => EdgeKind::ReadsUniform,
            _ => EdgeKind::Calls,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Confidence {
    Exact,
    Local,
    Ambiguous,
    Unresolved,
    /// The call goes to a module that is not in the repository: never link it by name.
    External,
}

impl Confidence {
    pub fn as_str(&self) -> &'static str {
        match self {
            Confidence::Exact => "exact",
            Confidence::Local => "local",
            Confidence::Ambiguous => "ambiguous",
            Confidence::Unresolved => "unresolved",
            Confidence::External => "external",
        }
    }

    pub fn from_str_db(s: &str) -> Self {
        match s {
            "exact" => Confidence::Exact,
            "local" => Confidence::Local,
            "ambiguous" => Confidence::Ambiguous,
            "external" => Confidence::External,
            _ => Confidence::Unresolved,
        }
    }
}

/// Output produced by a `LanguageExtractor` for a single source file.
#[derive(Debug, Default, Clone)]
pub struct ExtractedFile {
    pub symbols: Vec<ExtractedSymbol>,
    pub edges: Vec<ExtractedEdge>,
    /// `(declaration, type)`: type of a field (`Motion::cache`), type returned by a function
    /// (`Motion::init()`), target of an alias (`Vec3`), root file of a package (`%lucid`). Types
    /// are written like `ExtractedEdge::receiver`, as seen from this file. In Rust, `*` holds the
    /// modules imported as a whole, and a leading `-` marks an import that is not `pub`.
    ///
    /// C++ also has marks: `*` for the namespaces that are used, `+` for the `.cpp` files that are
    /// included, `Motion::^` for the base classes (all separated by `|`), `Pool::<>` for a class
    /// whose template is specialized, `make::!` for a function that other files cannot call, and
    /// `!` for a file that could not be read entirely. A type that starts with `=` is another name
    /// of the same thing (`using a::make;`).
    ///
    /// JavaScript and TypeScript have more: imports (`Motion` is `"./motion.js"::Motion`), exports
    /// under another name (`^default`, `^=` for `module.exports`, `^*` for whole modules), what an
    /// object without a name holds (`{3}::cache`), and `*` for a file that is not a module, whose
    /// names are seen by every file (see `extract/js_scope.rs`).
    pub types: Vec<(String, String)>,
}

/// A symbol extracted from a file before database IDs are assigned.
/// `local_index` is its 0-based position in `ExtractedFile::symbols`.
#[derive(Debug, Clone)]
pub struct ExtractedSymbol {
    pub parent_index: Option<usize>,
    pub kind: SymbolKind,
    pub name: String,
    pub qualified_name: String,
    pub signature: String,
    pub doc: String,
    /// 1-based inclusive start line
    pub start_line: u32,
    /// 1-based inclusive end line
    pub end_line: u32,
    /// True for forward/header declarations (e.g. `.hpp` prototypes or Rust trait method signatures).
    pub is_declaration: bool,
}

/// A directed edge extracted from a file before cross-file resolution.
#[derive(Debug, Clone)]
pub struct ExtractedEdge {
    /// Index into `ExtractedFile::symbols` of the enclosing symbol (`None` for file-level edges).
    pub src_symbol_index: Option<usize>,
    /// Target symbol name (e.g. `painted_incidence`, `Type::method`) or included relative file path.
    pub dst_name: String,
    pub kind: EdgeKind,
    /// 1-based line number where the reference occurs
    pub line: u32,
    /// What the call is made on, when the name alone is not enough to link it. In every language,
    /// `?` stands for an object whose type is unknown (`obj.at()`) or a variable (`callback()`).
    ///
    /// Python:
    /// - `@Motion`: a class of the same file (`Motion.at()`);
    /// - `numpy.add`, `.motion`: an import path (`np.add.at()`), several being separated by `|`
    ///   (`try: import a as x` / `except ImportError: import b as x`). A bare name defined
    ///   nowhere in the file comes from `builtins`, or from the modules imported with `*`.
    ///
    /// Zig:
    /// - `@Motion::init()::cache`: a path from a declaration of the same file, or of another one
    ///   (`@../chunk.zig::Chunk`); `@` alone is the file itself, which is a type;
    /// - `%std::ArrayList()`: the same, from an imported package.
    ///
    /// Rust: the same as Zig, with paths from the module of the call (`@crate::Motion::new()`),
    /// and what holds the object in front: `~` for `Option`, `*` for `Vec`... (see
    /// `extract/rust_std.rs`), `[]` being the step that takes it out (`~@Motion::[]`).
    ///
    /// C++:
    /// - `@a::Pool/motions::[]`: a path looked up from the namespaces and classes around the call
    ///   (see `receivers/type_expr.rs`), `&` in front standing for a pointer;
    /// - `@a::Pool/`: no object, the call is made there (`at()`);
    /// - `@a::Motion::`: the class or namespace is written in the call (`Motion::at()`).
    ///
    /// JavaScript and TypeScript (see `extract/js_scope.rs`):
    /// - `@Motion::cache`, `"./motion.js"::Motion`: a path from a declaration of the file, or from
    ///   another module; `%Array<@Motion>`: something of the language;
    /// - `=@make`: no object, this is what is called (`make()`, `new Motion()`, `<Motion />`);
    /// - `@Motion::^::`: the call is made on `super`.
    pub receiver: Option<String>,
}

/// Stored symbol row returned by DB queries.
#[derive(Debug, Clone)]
pub struct SymbolRecord {
    pub id: i64,
    pub file_id: i64,
    pub file_path: String,
    pub language: String,
    pub parent_id: Option<i64>,
    pub kind: SymbolKind,
    pub name: String,
    pub qualified_name: String,
    pub signature: String,
    pub doc: String,
    pub start_line: u32,
    pub end_line: u32,
    pub is_declaration: bool,
}

/// Stored edge row returned by DB queries.
#[derive(Debug, Clone)]
pub struct EdgeRecord {
    pub id: i64,
    pub src_file_path: String,
    pub src_symbol_id: Option<i64>,
    pub src_qualified_name: Option<String>,
    pub dst_symbol_id: Option<i64>,
    pub dst_file_path: Option<String>,
    pub dst_qualified_name: Option<String>,
    pub dst_name: String,
    pub kind: EdgeKind,
    pub line: u32,
    pub confidence: Confidence,
}

#[derive(Debug, Clone)]
pub struct FileMeta {
    pub id: i64,
    pub path: String,
    pub language: String,
    pub mtime_ns: i64,
    pub size_bytes: i64,
    pub line_count: u32,
}

#[derive(Debug, Clone, Default)]
pub struct ScanReport {
    pub files_scanned: usize,
    pub files_reindexed: usize,
    pub files_removed: usize,
    pub total_files: usize,
    pub total_symbols: usize,
    pub total_edges: usize,
    pub elapsed_ms: u128,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HotspotSort {
    Score,
    FanIn,
    FanOut,
    Size,
}

impl HotspotSort {
    pub fn as_str(&self) -> &'static str {
        match self {
            HotspotSort::Score => "score",
            HotspotSort::FanIn => "fan-in",
            HotspotSort::FanOut => "fan-out",
            HotspotSort::Size => "size",
        }
    }

    pub fn from_str_loose(s: &str) -> Option<Self> {
        match s.to_ascii_lowercase().as_str() {
            "score" => Some(HotspotSort::Score),
            "fan-in" | "fan_in" | "fanin" | "in" => Some(HotspotSort::FanIn),
            "fan-out" | "fan_out" | "fanout" | "out" => Some(HotspotSort::FanOut),
            "size" | "lines" => Some(HotspotSort::Size),
            _ => None,
        }
    }
}

#[derive(Debug, Clone)]
pub struct HotspotRecord {
    pub symbol: SymbolRecord,
    pub fan_in: usize,
    pub fan_out: usize,
    pub lines: u32,
    pub score: u64,
}

#[derive(Debug, Clone)]
pub struct FileHotspotRecord {
    pub path: String,
    pub language: String,
    pub line_count: u32,
    pub symbol_count: usize,
    pub edge_count: usize,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn supported_extensions_match_from_extension() {
        for ext in SUPPORTED_EXTENSIONS {
            assert!(
                Language::from_extension(ext).is_some(),
                "SUPPORTED_EXTENSIONS entry '{ext}' not recognized by Language::from_extension"
            );
        }
    }
}
