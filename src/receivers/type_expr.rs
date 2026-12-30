//! Types and receivers of the languages with generic types, as their extractors write them:
//!
//! - `@Motion`: a name, looked up from the top; `@a::Pool/Motion`: the same name, looked up from
//!   `a::Pool`, then from `a`...;
//! - `%std::primitive`: something from outside;
//! - `$T0`: first parameter of the generic type that declares it, `$F0`: of the generic function;
//! - `?`: unknown;
//! - `&` in front: a pointer to it.
//!
//! Steps follow, separated by `::`: a member, `get()` for what a call returns, `[]` for an
//! element, `*` and `~` for what a pointer leads to, `#0` for a part. A name may have arguments:
//! `@std::vector<@Motion>`.

#[derive(Debug, Clone, PartialEq)]
pub struct TypeExpr {
    pub pointers: usize,
    pub root: Root,
    pub steps: Vec<Step>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Root {
    Unknown,
    /// Name to look up from this scope.
    Scope(String),
    Outside,
    /// `T0`, `F0`.
    Param(String),
}

#[derive(Debug, Clone, PartialEq)]
pub struct Step {
    pub name: String,
    pub args: Vec<TypeExpr>,
    pub is_call: bool,
}

/// Nested arguments understood in a type.
const MAX_NESTING: u32 = 16;

impl TypeExpr {
    const UNKNOWN: Self = Self {
        pointers: 0,
        root: Root::Unknown,
        steps: Vec::new(),
    };

    pub fn parse(text: &str) -> Self {
        let mut rest = text;
        parse(&mut rest, MAX_NESTING)
            .filter(|_| rest.is_empty())
            .unwrap_or(Self::UNKNOWN)
    }
}

fn parse(rest: &mut &str, nesting: u32) -> Option<TypeExpr> {
    if nesting == 0 {
        return None;
    }
    let base = rest.trim_start_matches('&');
    let pointers = rest.len() - base.len();
    let kind = base.chars().next()?;
    *rest = &base[kind.len_utf8()..];
    let root = match kind {
        '?' => Root::Unknown,
        '%' => Root::Outside,
        '$' => {
            let end = end_of(rest, |c| !c.is_ascii_alphanumeric());
            let param = rest[..end].to_string();
            *rest = rest[end..].trim_start_matches(':');
            Root::Param(param)
        }
        '@' => {
            let end = end_of(rest, |c| {
                !c.is_alphanumeric() && !matches!(c, '_' | ':' | '$')
            });
            match rest[end..].strip_prefix('/') {
                Some(path) => {
                    let scope = rest[..end].to_string();
                    *rest = path;
                    Root::Scope(scope)
                }
                None => Root::Scope(String::new()),
            }
        }
        _ => return None,
    };
    let mut steps = Vec::new();
    while !rest.is_empty() && !rest.starts_with([',', '>']) {
        let end = end_of(rest, |c| matches!(c, '<' | '(' | ':' | ',' | '>'));
        let name = rest[..end].to_string();
        *rest = &rest[end..];
        let mut args = Vec::new();
        if let Some(inside) = rest.strip_prefix('<') {
            *rest = inside;
            while !rest.starts_with('>') {
                args.push(parse(rest, nesting - 1)?);
                *rest = rest.strip_prefix(',').unwrap_or(rest);
            }
            *rest = &rest[1..];
        }
        let is_call = rest.starts_with("()");
        if is_call {
            *rest = &rest[2..];
        }
        if name.is_empty() {
            return None;
        }
        steps.push(Step {
            name,
            args,
            is_call,
        });
        match rest.strip_prefix("::") {
            Some(next) => *rest = next,
            None => break,
        }
    }
    Some(TypeExpr {
        pointers,
        root,
        steps,
    })
}

fn end_of(text: &str, is_end: impl Fn(char) -> bool) -> usize {
    text.find(is_end).unwrap_or(text.len())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn types_are_read_back() {
        let ty = TypeExpr::parse("&@a::Pool/std::map<%std::primitive,&@a::Pool/Motion>::[]::at()");
        assert_eq!((ty.pointers, &ty.root), (1, &Root::Scope("a::Pool".into())));
        let names: Vec<(&str, usize, bool)> = ty
            .steps
            .iter()
            .map(|s| (s.name.as_str(), s.args.len(), s.is_call))
            .collect();
        assert_eq!(
            names,
            [
                ("std", 0, false),
                ("map", 2, false),
                ("[]", 0, false),
                ("at", 0, true)
            ]
        );
        assert_eq!(ty.steps[1].args[1].pointers, 1);
        assert_eq!(ty.steps[1].args[1].steps[0].name, "Motion");

        let of_scope = TypeExpr::parse("@a::Pool/");
        assert_eq!(of_scope.root, Root::Scope("a::Pool".into()));
        assert!(of_scope.steps.is_empty());
        let param = TypeExpr::parse("$T0::get<$F1>()::*");
        assert_eq!(param.root, Root::Param("T0".into()));
        assert_eq!(param.steps.len(), 2);
        assert_eq!(param.steps[0].args[0].root, Root::Param("F1".into()));

        for broken in [
            "", "Motion", "@a<", "@a<@b", "@a<@b>>", "@::a", "@a::::b", "@a(b",
        ] {
            assert_eq!(TypeExpr::parse(broken).root, Root::Unknown, "{broken}");
        }
        let deep = "@a<".repeat(5000) + &">".repeat(5000);
        assert_eq!(TypeExpr::parse(&deep), TypeExpr::UNKNOWN);
    }
}
