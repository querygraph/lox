//! Compare every proved example with its compiled C++.
mod compiled;

use serde_json::Value;
use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
    process::Command,
};

/// Assess every function and return the proved rows.
fn proved(file: &Path, out: &Path) -> Vec<Value> {
    let run = Command::new(env!("CARGO_BIN_EXE_lox"))
        .arg("assess")
        .arg(file)
        .arg("--json")
        .arg("--out")
        .arg(out)
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&run.stdout);
    let report: Value = serde_json::from_str(&text)
        .unwrap_or_else(|e| panic!("{e}: {text}\n{}", String::from_utf8_lossy(&run.stderr)));
    let rows = report["functions"].as_array().expect("a report").iter();
    rows.filter(|r| r["verdict"] == "proved").cloned().collect()
}

/// The number of functions with a contract, one for each block of rules.
fn contracts(text: &str) -> usize {
    let rule = |line: &&str| line.trim_start().starts_with("//@");
    let lines = text.lines().collect::<Vec<_>>();
    lines
        .windows(2)
        .filter(|w| rule(&w[0]) && !rule(&w[1]))
        .count()
}

fn check(file: &Path) {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("check");
    let rows = proved(file, &out);
    let wanted = contracts(&fs::read_to_string(file).unwrap());
    let found = rows.iter().map(|r| &r["line"]).collect::<Vec<_>>();
    let distinct = found.iter().map(|l| l.as_u64()).collect::<BTreeSet<_>>();
    assert!(
        wanted > 0 && distinct.len() == wanted,
        "{}: {wanted} contracts, but proofs only for lines {found:?}",
        file.display()
    );
    let count =
        compiled::compare(file, &rows, &out).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
    println!(
        "{}: {} functions, {count} inputs",
        file.display(),
        rows.len()
    );
}

/// These need another source before them, or have two threads.
const ELSEWHERE: [&str; 5] = [
    "links.cpp",
    "maximum.cpp",
    "probe.cpp",
    "publication.cpp",
    "store_buffer.cpp",
];

#[test]
#[ignore = "requires native FTLC, Clang and AnTT"]
fn examples_match_their_compiled_code() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/cpp");
    let mut files = fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect::<Vec<PathBuf>>();
    files.sort();
    let named = |name: &str| files.iter().any(|f| f.ends_with(name));
    assert!(ELSEWHERE.iter().all(|name| named(name)));
    files.retain(|f| !ELSEWHERE.iter().any(|name| f.ends_with(name)));
    for file in files {
        check(&file);
    }
}

#[test]
#[ignore = "requires native FTLC, Clang and AnTT"]
fn documentation_examples_match_their_compiled_code() {
    let text = include_str!("../README.md");
    let mut blocks = 0;
    for part in text.split("```cpp\n").skip(1) {
        let code = part.split("```").next().unwrap();
        if !code.contains("//@") {
            continue;
        }
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("case.cpp");
        fs::write(&file, code).unwrap();
        check(&file);
        blocks += 1;
    }
    assert!(blocks >= 4, "found {blocks} examples in the README");
}

/// Give the comparison the proof of one source and the program of another.
#[test]
#[ignore = "requires native FTLC, Clang and AnTT"]
fn a_program_that_differs_from_its_model_is_found() {
    const HEADER: &str = "#include <sys/mman.h>\n";
    for (what, source, from, to, reason) in [
        (
            "a local that lives longer than the call",
            "//@ returns x\nunsigned f(unsigned x) { unsigned y = x; return y; }\n",
            "unsigned y",
            "thread_local unsigned y",
            "the result",
        ),
        (
            "an initializer of a range",
            "//@ returns x + 6u\nunsigned f(unsigned x) {\n    unsigned a[3] = {1u, 2u, 3u}, s = x;\n    for (unsigned v : a) s += v;\n    return s;\n}\n",
            "for (",
            "for (s = 0u; ",
            "the result",
        ),
        (
            "a cast that rereads the storage",
            "//@ returns x != 0u\nbool f(unsigned x) { return (bool)x; }\n",
            "(bool)x",
            "(bool&)x",
            "the result",
        ),
        (
            "a constant with another value on the target",
            "//@ returns x | 4096u\nunsigned f(unsigned x) { return x | 4096u; }\n",
            "x | 4096u; }",
            "x | MAP_ANON; }",
            "the result",
        ),
        (
            "a member of a base class",
            "struct B { unsigned x; }; struct D : B { unsigned x; };\nunsigned g(const B& b) { return b.x; }\n//@ returns d.x\nunsigned f(const D& d) { return d.x; }\n",
            "return d.x; }",
            "return g(d); }",
            "the result",
        ),
        (
            "one wrong answer at the end of the range",
            "//@ returns x\nunsigned f(unsigned x) { return x; }\n",
            "return x;",
            "return x == 4294967295u ? 0u : x;",
            "the result",
        ),
        (
            "a second write",
            "struct S {\n    unsigned n, m;\n    //@ ensures this->n == v\n    void f(unsigned v) { n = v; }\n};\n",
            "n = v; }",
            "n = v; m = v; }",
            "declared writes",
        ),
        (
            "an overflow with the expected answer",
            "//@ returns 1u\nunsigned f(int x) { return 1u; }\n",
            "return 1u; }",
            "int y = x + 1; return y > x ? 1u : 1u; }",
            "signed integer overflow",
        ),
        (
            "a read outside of an array",
            "//@ returns x\nunsigned f(unsigned x) { unsigned a[2] = {x, x}; return a[0]; }\n",
            "return a[0]",
            "return a[x & 7u] == a[0] ? x : x",
            "out of bounds",
        ),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("case.cpp");
        let out = dir.path().join("check");
        let source = format!("{HEADER}{source}");
        fs::write(&file, &source).unwrap();
        let rows = proved(&file, &out);
        assert_eq!(rows.len(), 1, "{what}");
        compiled::compare(&file, &rows, &out).unwrap_or_else(|e| panic!("{what}: {e}"));
        assert_eq!(source.matches(from).count(), 1, "{what}");
        fs::write(&file, source.replace(from, to)).unwrap();
        let found = compiled::compare(&file, &rows, &out).expect_err(what);
        assert!(found.contains(reason), "{what}: {found}");
    }
}
