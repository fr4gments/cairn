//! Standard Rust containers, as far as they tell which type a chain of calls leads to.
//!
//! A type is written with a prefix for each container around it, the outermost first:
//! - `~`: `Option`, `Result`;
//! - `*`: `Vec`, slices, sets, iterators;
//! - `#`: maps, by the type of their values, and iterators of pairs, by their second element;
//! - `,`: a pair, by its second element;
//! - `^`: `Mutex`, `RwLock`;
//! - `!`: `RefCell`, `Cell`, and the locks that give their content without a `Result`;
//! - `=`: `OnceCell`, `OnceLock`.
//!
//! References and smart pointers are left out: they give access to the methods of what they hold.

/// Receiver of a call to a variable, which holds a closure.
pub const CLOSURE: &str = "%std::ops::Fn";

pub fn is_primitive(name: &str) -> bool {
    matches!(
        name,
        "f32"
            | "f64"
            | "bool"
            | "char"
            | "str"
            | "usize"
            | "isize"
            | "u8"
            | "u16"
            | "u32"
            | "u64"
            | "u128"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "i128"
    )
}

pub const WRAPPERS: [char; 7] = ['~', '*', '#', ',', '^', '!', '='];

/// What a standard generic type is made of.
pub enum Container {
    /// Prefix, and position of the type argument it applies to.
    Wrapper(&'static str, usize),
    /// `Box<T>`: used like a `T`.
    Transparent,
}

pub fn container(name: &str) -> Option<Container> {
    Some(match name {
        "Option" | "Result" | "Poll" => Container::Wrapper("~", 0),
        "Vec" | "VecDeque" | "HashSet" | "BTreeSet" | "BinaryHeap" | "LinkedList" | "Iter"
        | "IterMut" | "IntoIter" | "Peekable" | "Rev" => Container::Wrapper("*", 0),
        "HashMap" | "BTreeMap" => Container::Wrapper("#", 1),
        "Mutex" | "RwLock" => Container::Wrapper("^", 0),
        "RefCell" | "Cell" => Container::Wrapper("!", 0),
        "OnceCell" | "OnceLock" => Container::Wrapper("=", 0),
        "Box" | "Rc" | "Arc" | "Cow" | "Pin" | "Ref" | "RefMut" | "MutexGuard"
        | "RwLockReadGuard" | "RwLockWriteGuard" | "LazyLock" | "LazyCell" | "ManuallyDrop"
        | "Reverse" | "Wrapping" | "Lazy" => Container::Transparent,
        // Bevy: parameters of a system.
        "Res" | "ResMut" | "NonSend" | "NonSendMut" | "Single" | "Mut" => Container::Transparent,
        _ => return None,
    })
}

/// Containers around what `segment` gives, from a type that has the containers `wraps`. Besides
/// `method()`, a segment is `[]` for an element or for the content of `Some(x)`, `[i]` for an
/// index, `1` for the second element of a pair. `None` when it is not known.
pub fn step(wraps: &str, segment: &str) -> Option<String> {
    let outer = wraps.chars().next()?;
    let inner = &wraps[outer.len_utf8()..];
    let same = || Some(wraps.to_string());
    let content = || Some(inner.to_string());
    let with = |prefix: &str| Some(format!("{prefix}{inner}"));
    let method = segment.strip_suffix("()").unwrap_or("");
    if matches!(method, "clone" | "to_owned" | "by_ref") {
        return same();
    }
    match outer {
        '~' => match (segment, method) {
            ("[]", _) => content(),
            (_, "unwrap" | "expect" | "unwrap_or" | "unwrap_or_else" | "unwrap_or_default") => {
                content()
            }
            (_, "unwrap_unchecked" | "insert" | "get_or_insert" | "get_or_insert_with") => {
                content()
            }
            (
                _,
                "as_ref" | "as_mut" | "as_deref" | "as_deref_mut" | "ok" | "ok_or" | "ok_or_else",
            )
            | (_, "map_err" | "cloned" | "copied" | "take" | "or" | "or_else" | "filter")
            | (_, "context" | "with_context" | "replace" | "inspect" | "inspect_err") => same(),
            (_, "iter" | "iter_mut" | "into_iter") => with("*"),
            (_, "flatten") if inner.starts_with('~') => content(),
            _ => None,
        },
        '*' => match (segment, method) {
            ("[]" | "[i]", _) | (_, "swap_remove" | "remove") => content(),
            (_, "get" | "get_mut" | "first" | "first_mut" | "last" | "last_mut" | "pop")
            | (_, "pop_front" | "pop_back" | "front" | "front_mut" | "back" | "back_mut")
            | (_, "next" | "next_back" | "nth" | "peek" | "peek_mut" | "find" | "min" | "max")
            | (_, "min_by_key" | "max_by_key" | "min_by" | "max_by" | "reduce") => with("~"),
            (
                _,
                "iter" | "iter_mut" | "into_iter" | "drain" | "rev" | "skip" | "take" | "filter",
            )
            | (_, "chain" | "cloned" | "copied" | "step_by" | "peekable" | "skip_while")
            | (_, "take_while" | "as_slice" | "as_mut_slice" | "to_vec" | "inspect" | "fuse")
            | (_, "cycle" | "into_boxed_slice" | "split_off" | "as_ref" | "as_mut") => same(),
            (_, "enumerate") => with("#"),
            (_, "chunks" | "chunks_exact" | "chunks_mut" | "windows") => with("**"),
            (_, "flatten") if inner.starts_with(['*', '~']) => Some(format!("*{}", &inner[1..])),
            _ => None,
        },
        '#' => match (segment, method) {
            ("[]", _) => with(","),
            ("[i]", _) | (_, "or_insert" | "or_insert_with" | "or_default") => content(),
            (_, "get" | "get_mut" | "remove" | "insert") => with("~"),
            (_, "values" | "values_mut" | "into_values") => with("*"),
            (_, "next" | "last" | "find" | "pop_first" | "pop_last" | "first_key_value")
            | (_, "last_key_value" | "max_by_key" | "min_by_key") => with("~,"),
            (_, "entry" | "and_modify" | "iter" | "iter_mut" | "into_iter" | "drain" | "rev")
            | (_, "skip" | "take" | "filter" | "peekable" | "range" | "range_mut") => same(),
            _ => None,
        },
        ',' if segment == "1" => content(),
        '^' => match method {
            "lock" | "read" | "write" | "try_lock" | "try_read" | "try_write" | "get_mut"
            | "into_inner" => with("~"),
            _ => None,
        },
        '!' => match method {
            "borrow" | "borrow_mut" | "get" | "get_mut" | "take" | "replace" | "into_inner" => {
                content()
            }
            // Locks of other crates than the standard library.
            "lock" | "read" | "write" | "blocking_lock" => content(),
            "try_borrow" | "try_borrow_mut" | "try_lock" | "try_read" | "try_write" => with("~"),
            _ => None,
        },
        '=' => match method {
            "get" | "get_mut" | "take" | "into_inner" => with("~"),
            "get_or_init" => content(),
            _ => None,
        },
        _ => None,
    }
}

/// True when the parameters of a closure given to this method are elements of what it is called
/// on: `xs.iter().any(|x| x.at())`.
pub fn passes_elements(method: &str) -> bool {
    matches!(
        method,
        "map"
            | "for_each"
            | "filter"
            | "any"
            | "all"
            | "find"
            | "position"
            | "rposition"
            | "flat_map"
            | "filter_map"
            | "find_map"
            | "and_then"
            | "is_some_and"
            | "is_ok_and"
            | "is_none_or"
            | "map_or"
            | "map_or_else"
            | "inspect"
            | "take_while"
            | "skip_while"
            | "map_while"
            | "partition"
            | "min_by_key"
            | "max_by_key"
            | "min_by"
            | "max_by"
            | "sort_by"
            | "sort_by_key"
            | "sort_unstable_by"
            | "sort_unstable_by_key"
            | "sort_by_cached_key"
            | "dedup_by_key"
            | "retain"
            | "retain_mut"
            | "extract_if"
            | "reduce"
            | "try_for_each"
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Follows `a.b.c` from a type.
    fn follow(wraps: &str, steps: &str) -> Option<String> {
        steps
            .split('.')
            .try_fold(wraps.to_string(), |w, s| step(&w, s))
    }

    #[test]
    fn chains_lead_to_the_type_they_hold() {
        let known = |w, s| follow(w, s).unwrap();
        assert_eq!(known("~", "as_ref().unwrap()"), "");
        assert_eq!(known("*", "iter().rev().next().[]"), "");
        assert_eq!(known("*~", "iter().flatten().[]"), "");
        assert_eq!(known("#", "values().[]"), "");
        assert_eq!(known("#", "entry().or_default()"), "");
        assert_eq!(known("#", "[].1"), "");
        assert_eq!(known("*", "iter().enumerate().[].1"), "");
        assert_eq!(known("^", "lock().unwrap()"), "");
        assert_eq!(known("#*", "get_mut().[].iter()"), "*");
        assert_eq!(follow("*", "map()"), None);
        assert_eq!(follow("#", "[].0"), None);
    }
}
