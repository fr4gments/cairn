//! Types written in JSDoc comments, the only ones that JavaScript has.

/// What a `/** ... */` comment says, its types written like those of `js_scope`.
#[derive(Debug, Default, PartialEq)]
pub struct Doc {
    /// `@type {Motion}`
    pub ty: Option<String>,
    pub returns: Option<String>,
    /// `@param {Motion} motion`; `@param {Motion} options.motion` is not kept.
    pub params: Vec<(String, String)>,
    /// `@typedef {Motion} Name`, and `{Name}::cache` for each `@property` that follows.
    pub typedefs: Vec<(String, String)>,
}

/// `describe` gives the type that a name stands for.
pub fn read(comment: &str, describe: &dyn Fn(&str) -> String) -> Doc {
    let mut doc = Doc::default();
    if !comment.starts_with("/**") || !comment.contains('@') {
        return doc;
    }
    let text = comment.trim_start_matches("/**").trim_end_matches("*/");
    let lines = text.lines().map(|line| {
        let line = line.trim_start();
        line.strip_prefix('*').unwrap_or(line)
    });
    let text = lines.collect::<Vec<_>>().join("\n");
    let mut object: Option<String> = None;
    for tag in tags(&text) {
        let (kind, rest) = tag.split_once(char::is_whitespace).unwrap_or((tag, ""));
        if kind == "import" {
            doc.typedefs.extend(imports(rest));
            continue;
        }
        let Some((ty, rest)) = braces(rest.trim_start()) else {
            continue;
        };
        let ty = parse(ty, describe);
        let name = rest.trim_start().trim_start_matches('[');
        let end = name
            .find(|c: char| !c.is_alphanumeric() && !matches!(c, '_' | '$' | '.'))
            .unwrap_or(name.len());
        let name = name[..end].to_string();
        match kind {
            "type" => doc.ty = Some(ty),
            "return" | "returns" => doc.returns = Some(ty),
            "param" | "arg" | "argument" if !name.is_empty() && !name.contains('.') => {
                doc.params.push((name, ty));
            }
            "typedef" if !name.is_empty() => {
                object = (ty == unknown()).then(|| name.clone());
                doc.typedefs.push((name, ty));
            }
            "property" | "prop" if !name.is_empty() && !name.contains('.') => {
                let Some(object) = &object else { continue };
                if let Some((last, of)) = doc.typedefs.iter_mut().find(|(n, _)| n == object) {
                    *of = format!("@{{{last}}}");
                }
                doc.typedefs.push((format!("{{{object}}}::{name}"), ty));
            }
            _ => {}
        }
    }
    doc
}

/// `param {Motion} motion`, for each `@` that starts a line or follows a space.
fn tags(text: &str) -> impl Iterator<Item = &str> {
    let mut starts: Vec<usize> = Vec::new();
    let mut depth = 0i32;
    let mut before = ' ';
    for (i, c) in text.char_indices() {
        match c {
            '{' => depth += 1,
            '}' => depth = (depth - 1).max(0),
            '@' if depth == 0 && before.is_whitespace() => starts.push(i + 1),
            _ => {}
        }
        before = c;
    }
    let ends: Vec<usize> = starts
        .iter()
        .skip(1)
        .map(|start| start - 1)
        .chain([text.len()])
        .collect();
    starts.into_iter().zip(ends).map(|(a, b)| &text[a..b])
}

/// `{a} b` gives `a` and ` b`.
fn braces(text: &str) -> Option<(&str, &str)> {
    let mut depth = 0;
    for (i, c) in text.char_indices() {
        match c {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    return Some((&text[1..i], &text[i + 1..]));
                }
            }
            _ if depth == 0 => return None,
            _ => {}
        }
    }
    None
}

/// `{ Motion, Walk as Step } from './motion.js'`
fn imports(text: &str) -> Vec<(String, String)> {
    let Some((names, rest)) = braces(text.trim_start()) else {
        return Vec::new();
    };
    let Some(module) = rest.split(['\'', '"']).nth(1) else {
        return Vec::new();
    };
    names
        .split(',')
        .filter_map(|name| {
            let mut words = name.split_whitespace();
            let name = words.next()?;
            let own = words.last().unwrap_or(name);
            Some((own.to_string(), format!("\"{module}\"::{name}")))
        })
        .collect()
}

pub fn parse(text: &str, describe: &dyn Fn(&str) -> String) -> String {
    let mut parser = Parser {
        rest: text.trim(),
        describe,
        depth: 0,
    };
    let ty = parser.union();
    parser.skip();
    if parser.rest.is_empty() {
        ty
    } else {
        unknown()
    }
}

fn unknown() -> String {
    "?".to_string()
}

struct Parser<'a> {
    rest: &'a str,
    describe: &'a dyn Fn(&str) -> String,
    depth: u32,
}

impl<'a> Parser<'a> {
    fn skip(&mut self) {
        self.rest = self.rest.trim_start();
    }

    fn eat(&mut self, token: &str) -> bool {
        self.skip();
        match self.rest.strip_prefix(token) {
            Some(rest) => {
                self.rest = rest;
                true
            }
            None => false,
        }
    }

    /// Goes to the end, so that the whole type is unknown.
    fn fail(&mut self) -> String {
        self.rest = "";
        unknown()
    }

    fn union(&mut self) -> String {
        self.depth += 1;
        if self.depth > 16 {
            return self.fail();
        }
        self.eat("|");
        let mut parts = vec![self.postfix()];
        while self.eat("|") {
            parts.push(self.postfix());
        }
        self.depth -= 1;
        super::js_scope::union(parts)
    }

    fn postfix(&mut self) -> String {
        while self.eat("?") || self.eat("!") || self.eat("...") {}
        let mut ty = self.primary();
        loop {
            if self.eat("[]") {
                ty = format!("%Array<{ty}>");
            } else if !self.eat("=") {
                return ty;
            }
        }
    }

    fn primary(&mut self) -> String {
        if self.eat("(") {
            let ty = self.union();
            // `(motion: Motion) => void`
            if !self.eat(")") || self.eat("=>") {
                return self.fail();
            }
            return ty;
        }
        if self.eat("*") {
            return unknown();
        }
        self.skip();
        if let Some(quote) = self.rest.chars().next().filter(|c| matches!(c, '"' | '\'')) {
            let Some(end) = self.rest[1..].find(quote) else {
                return self.fail();
            };
            self.rest = &self.rest[end + 2..];
            return "%string".to_string();
        }
        let name = self.word();
        match name {
            "" => return self.fail(),
            "typeof" => return self.primary(),
            "import" => {
                let module = self.rest.split(['\'', '"']).nth(1).unwrap_or("");
                let Some(end) = self.rest.find(')') else {
                    return self.fail();
                };
                self.rest = &self.rest[end + 1..];
                let mut path = format!("\"{module}\"");
                for name in self.word().split('.').filter(|name| !name.is_empty()) {
                    path = format!("{path}::{name}");
                }
                return path + &self.arguments();
            }
            "function" | "Function" => return self.fail(),
            _ => {}
        }
        let arguments = self.arguments();
        match name {
            "any" | "unknown" | "object" => unknown(),
            "Object" if arguments.is_empty() => unknown(),
            "Object" => format!("%Record{arguments}"),
            "null" | "undefined" | "void" | "never" => "%null".to_string(),
            "string" | "String" => "%string".to_string(),
            "number" | "Number" | "boolean" | "Boolean" | "bigint" | "symbol" | "true"
            | "false" => "%number".to_string(),
            _ if name.starts_with(|c: char| c.is_ascii_digit()) => "%number".to_string(),
            // `@template T`
            _ if name.len() == 1 => unknown(),
            _ => match (self.describe)(name) {
                ty if ty == "?" => ty,
                ty => ty + &arguments,
            },
        }
    }

    fn word(&mut self) -> &'a str {
        self.skip();
        let end = self
            .rest
            .find(|c: char| !c.is_alphanumeric() && !matches!(c, '_' | '$' | '.'))
            .unwrap_or(self.rest.len());
        let (word, rest) = self.rest.split_at(end);
        self.rest = rest;
        word.trim_matches('.')
    }

    fn arguments(&mut self) -> String {
        if !self.eat("<") {
            return String::new();
        }
        let mut arguments = vec![self.union()];
        while self.eat(",") {
            arguments.push(self.union());
        }
        if !self.eat(">") {
            self.fail();
        }
        format!("<{}>", arguments.join(","))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn types_of_comments_are_read() {
        let describe = |name: &str| format!("@{}", name.replace('.', "::"));
        let ty = |text: &str| parse(text, &describe);
        assert_eq!(ty("Motion"), "@Motion");
        assert_eq!(ty("?a.Motion="), "@a::Motion");
        assert_eq!(ty("Motion|null"), "@Motion");
        assert_eq!(ty("(Motion | Walk)[]"), "%Array<%|<@Motion,@Walk>>");
        assert_eq!(ty("Object<string, Motion>"), "%Record<%string,@Motion>");
        assert_eq!(ty("Map.<string, Motion>"), "@Map<%string,@Motion>");
        assert_eq!(
            ty("import('./a.js').Pool<Motion>"),
            "\"./a.js\"::Pool<@Motion>"
        );
        assert_eq!(ty("'a' | 'b'"), "%string");
        for other in [
            "*",
            "",
            "{a: Motion}",
            "function(Motion): Walk",
            "(m: Motion) => Walk",
        ] {
            assert_eq!(ty(other), "?", "{other}");
        }
        assert_eq!(ty(&"(".repeat(5000)), "?");

        let doc = read(
            "/**
 * Moves things, see {@link Motion}.
 * @param {Motion} motion - the @param {Walk} no
 * @param {Object} [options={}]
 * @param {Walk} options.walk
 * @returns {Promise<Motion>} later
 * @typedef {import('./a.js').Motion} Moved
 * @import { Pool, Walk as Step } from './b.js'
 * @typedef {Object} Options
 * @property {Motion} [motion] what moves
 * @property {Walk} motion.walk
 */",
            &describe,
        );
        let pair = |a: &str, b: &str| (a.to_string(), b.to_string());
        assert_eq!(doc.returns.as_deref(), Some("@Promise<@Motion>"));
        assert_eq!(doc.params[0], pair("motion", "@Motion"));
        assert!(doc.params.contains(&pair("options", "?")));
        assert_eq!(
            doc.typedefs,
            [
                pair("Moved", "\"./a.js\"::Motion"),
                pair("Pool", "\"./b.js\"::Pool"),
                pair("Step", "\"./b.js\"::Walk"),
                pair("Options", "@{Options}"),
                pair("{Options}::motion", "@Motion"),
            ]
        );
        assert_eq!(read("/* @type {Motion} */", &describe), Doc::default());
    }
}
