//! What JavaScript itself provides: what its containers hold, and its functions.

use std::rc::Rc;

use super::js::Value;

/// A type that the repository does not declare.
pub fn named(name: &str, args: Vec<Value>) -> Value {
    let first = |args: Vec<Value>| args.into_iter().next().unwrap_or(Value::Unknown);
    let name = match name {
        "ReadonlyArray" => "Array",
        "ReadonlyMap" | "WeakMap" => "Map",
        "ReadonlySet" | "WeakSet" => "Set",
        "PromiseLike" => "Promise",
        "Partial" | "Required" | "Readonly" | "NonNullable" | "Pick" | "Omit" | "Exclude"
        | "Extract" | "InstanceType" | "NoInfer" => return first(args),
        "Awaited" => return awaited(&first(args)),
        "any" | "Object" | "Function" | "Parameters" | "ConstructorParameters" | "ThisType" => {
            return Value::Unknown;
        }
        _ => name,
    };
    Value::outside(name, args)
}

pub fn awaited(value: &Value) -> Value {
    match value {
        Value::Outside { name, args } if &**name == "Promise" => {
            args.first().cloned().unwrap_or(Value::Unknown)
        }
        Value::Many { is_union, of } => {
            Value::many(*is_union, of.iter().map(awaited).collect::<Vec<_>>())
        }
        other => other.clone(),
    }
}

/// Member `step` of something called `name`, or what its call gives.
pub fn member(name: &Rc<str>, args: &Rc<Vec<Value>>, step: &str, is_call: bool) -> Value {
    let arg = |i: usize| args.get(i).cloned().unwrap_or(Value::Unknown);
    let itself = || Value::Outside {
        name: Rc::clone(name),
        args: Rc::clone(args),
    };
    let array = |of: Value| Value::outside("Array", vec![of]);
    let pair = |a: Value, b: Value| Value::outside("Tuple", vec![a, b]);
    let part = step.strip_prefix('#').and_then(|i| i.parse::<usize>().ok());
    match (&**name, step) {
        ("Array" | "Tuple", "#await") => {
            Value::outside(name, args.iter().map(awaited).collect::<Vec<_>>())
        }
        ("Array", "[]") => arg(0),
        ("Array", _) if part.is_some() => arg(0),
        ("Array", "at" | "pop" | "shift" | "find" | "findLast") if is_call => arg(0),
        (
            "Array",
            "filter" | "slice" | "concat" | "reverse" | "sort" | "splice" | "fill" | "toSorted"
            | "toReversed" | "toSpliced" | "with" | "copyWithin",
        ) => itself(),
        ("Array", "entries") => array(pair(Value::lib(), arg(0))),
        ("Array", "values") => itself(),
        ("Array", "map" | "flatMap" | "flat") => array(Value::Unknown),
        ("Array", "reduce" | "reduceRight") => Value::Unknown,
        ("Tuple", _) if part.is_some() => arg(part.unwrap_or(0)),
        ("Tuple", _) => match Value::many(true, args.to_vec()) {
            Value::Outside { .. } => Value::lib(),
            of => member(&Rc::from("Array"), &Rc::new(vec![of]), step, is_call),
        },
        ("Map", "get") => arg(1),
        ("Map", "set") | ("Set", "add") => itself(),
        ("Map", "keys") => array(arg(0)),
        ("Map", "values") => array(arg(1)),
        ("Map", "entries") => array(pair(arg(0), arg(1))),
        ("Map", "[]") => pair(arg(0), arg(1)),
        ("Set", "[]") => arg(0),
        ("Set", "keys" | "values") => array(arg(0)),
        ("Promise", "catch" | "finally") => itself(),
        ("Promise", "then") => Value::outside("Promise", vec![Value::Unknown]),
        ("Record", _) => arg(1),
        ("WeakRef", "deref") => arg(0),
        (
            "Iterable"
            | "Iterator"
            | "IterableIterator"
            | "Generator"
            | "AsyncGenerator"
            | "AsyncIterable"
            | "AsyncIterator"
            | "AsyncIterableIterator"
            | "ArrayLike"
            | "IteratorObject"
            | "ArrayIterator"
            | "MapIterator"
            | "SetIterator",
            "[]",
        ) => arg(0),
        ("fn", "bind") => itself(),
        ("fn", "call" | "apply") if is_call => arg(0),
        ("fn", "call" | "apply" | "toString" | "name" | "length") => Value::lib(),
        // `make.other = ...`
        ("fn", _) => Value::Unknown,
        // `super.on()` may give back the object that it is called on.
        ("base", _) if is_call => Value::Unknown,
        ("Array" | "Map" | "Set" | "Promise" | "WeakRef", _) => Value::lib(),
        // `Ref<Motion>` may lead to a `Motion` in any way.
        _ if !args.iter().all(Value::is_outside) => Value::Unknown,
        _ if name.starts_with('"') => itself(),
        _ => Value::lib(),
    }
}

/// Parameter `param` of the function given to `step`: `motion` in `motions.forEach(motion => ...)`.
pub fn callback_param(name: &str, args: &Rc<Vec<Value>>, step: &str, param: usize) -> Value {
    let arg = |i: usize| args.get(i).cloned().unwrap_or(Value::Unknown);
    match (name, step, param) {
        (
            "Array",
            "forEach" | "map" | "filter" | "find" | "findIndex" | "findLast" | "findLastIndex"
            | "some" | "every" | "flatMap",
            0,
        ) => arg(0),
        ("Array", "sort" | "toSorted", _) | ("Array", "reduce" | "reduceRight", 1) => arg(0),
        ("Tuple", ..) => match Value::many(true, args.to_vec()) {
            Value::Outside { .. } => Value::lib(),
            of => callback_param("Array", &Rc::new(vec![of]), step, param),
        },
        ("Map", "forEach", 0) => arg(1),
        ("Map", "forEach", 1) => arg(0),
        ("Set", "forEach", _) => arg(0),
        ("Promise", "then", 0) => arg(0),
        _ => Value::Unknown,
    }
}

/// Types that everyone knows.
pub fn is_container(name: &str) -> bool {
    matches!(
        name,
        "Array" | "Map" | "Set" | "WeakMap" | "WeakSet" | "Promise" | "Date" | "RegExp" | "Error"
    ) || ["HTML", "SVG", "DOM", "CSS", "WebGL"]
        .iter()
        .any(|prefix| name.starts_with(prefix))
}

/// Functions and classes that every file can use without declaring them. The other ones may come from
/// a tool that adds the imports.
pub fn is_global(name: &str) -> bool {
    matches!(
        name,
        "fetch"
            | "alert"
            | "confirm"
            | "prompt"
            | "structuredClone"
            | "getComputedStyle"
            | "getSelection"
            | "matchMedia"
            | "addEventListener"
            | "removeEventListener"
            | "dispatchEvent"
            | "postMessage"
            | "requestIdleCallback"
            | "cancelIdleCallback"
            | "reportError"
            | "atob"
            | "btoa"
            | "escape"
            | "unescape"
            | "eval"
            | "scroll"
            | "scrollTo"
            | "scrollBy"
            | "importScripts"
            | "require"
            | "AbortController"
            | "Audio"
            | "Blob"
            | "Buffer"
            | "Comment"
            | "CustomEvent"
            | "Document"
            | "Element"
            | "Event"
            | "EventSource"
            | "EventTarget"
            | "File"
            | "FileReader"
            | "FormData"
            | "Headers"
            | "Image"
            | "MessageChannel"
            | "Node"
            | "Notification"
            | "Option"
            | "Path2D"
            | "Range"
            | "Request"
            | "Response"
            | "Selection"
            | "Text"
            | "URL"
            | "WebSocket"
            | "Worker"
    )
}

/// Modules that come with Node.js.
pub fn is_node_module(name: &str) -> bool {
    let first = name.split('/').next().unwrap_or(name);
    matches!(
        first,
        "assert"
            | "async_hooks"
            | "buffer"
            | "child_process"
            | "cluster"
            | "console"
            | "constants"
            | "crypto"
            | "dgram"
            | "diagnostics_channel"
            | "dns"
            | "domain"
            | "events"
            | "fs"
            | "http"
            | "http2"
            | "https"
            | "inspector"
            | "module"
            | "net"
            | "os"
            | "path"
            | "perf_hooks"
            | "process"
            | "querystring"
            | "readline"
            | "repl"
            | "stream"
            | "string_decoder"
            | "timers"
            | "tls"
            | "tty"
            | "url"
            | "util"
            | "v8"
            | "vm"
            | "worker_threads"
            | "zlib"
    )
}
