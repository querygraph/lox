//! End-to-end feature tests use FTLC on the original source, libclang for
//! typed extraction and both AnTT kernels for every successful assessment.
use serde_json::{Value, json};
use std::{fs, path::Path, process::Command};

fn run(dir: &Path, args: &[&str], want: i32) -> Value {
    let out = Command::new(env!("CARGO_BIN_EXE_lox"))
        .current_dir(dir)
        .args(args)
        .arg("--json")
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&out.stdout);
    assert_eq!(
        out.status.code(),
        Some(want),
        "{args:?}\n{text}\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    serde_json::from_str(&text).unwrap()
}

fn assess(text: &str, name: &str, want: &str) -> Value {
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("case.cpp");
    fs::write(&file, text).unwrap();
    let status = match want {
        "proved" => 0,
        "refuted" | "open" => 1,
        _ => 2,
    };
    let data = run(
        tmp.path(),
        &["assess", "case.cpp", "--only", name, "--out", "check"],
        status,
    );
    assert_eq!(fs::read_to_string(&file).unwrap(), text);
    let rows = data["functions"].as_array().unwrap();
    assert_eq!(rows.len(), 1);
    let r = &rows[0];
    assert_eq!(r["id"], name);
    assert_eq!(r["verdict"], want, "{name}: {r}");
    if want == "proved" {
        assert_eq!(r["evidence"]["kernels"], json!(["new", "proved"]));
        let project = tmp
            .path()
            .join("check")
            .join(r["project"].as_str().unwrap());
        let log = fs::read_to_string(project.join("kernels.log")).unwrap();
        assert!(
            log.contains("axioms: none") && log.ends_with("passed\n"),
            "{log}"
        );
    } else {
        assert!(r.get("evidence").is_none());
    }
    r.clone()
}

#[test]
#[ignore = "requires FTLC and AnTT"]
fn read_only_methods_bind_fields_by_identity() {
    let src = r#"
struct Range {
    unsigned start, end;
    unsigned first() const { return this->start; }
    //@ returns this->end - start + bias
    unsigned size(unsigned bias) const { return end - first() + bias; }
};
"#;
    let good = assess(src, "Range::size", "proved");
    assert_eq!(
        good["rule"]["contract"]["parameters"],
        json!(["bias", "this->end", "this->start"])
    );
    let bad = assess(
        &src.replace("end - first()", "first() - end"),
        "Range::size",
        "refuted",
    );
    assert_ne!(bad["example"]["result"], bad["example"]["expected"]);
    assert_eq!(good["rule"]["digest"], bad["rule"]["digest"]);
    assess(src, "Range::size", "proved");
}

#[test]
#[ignore = "requires FTLC"]
fn unsupported_member_access_is_not_an_input() {
    for source in [
        "struct S { unsigned x; unsigned get() { return x++; } };",
        "struct S { mutable unsigned x; unsigned get() const { return x; } };",
        "struct S { unsigned x : 7; unsigned get() const { return x; } };",
        "struct S { volatile unsigned x; unsigned get() const { return x; } };",
        "struct S { unsigned x; virtual unsigned get() const { return x; } };",
        "union S { unsigned x; bool y; unsigned get() const { return x; } };",
        "struct S { unsigned x; unsigned get() const { return S{}.x; } };",
    ] {
        let tmp = tempfile::tempdir().unwrap();
        fs::write(tmp.path().join("case.cpp"), source).unwrap();
        let no = run(tmp.path(), &["model", "case.cpp", "--only", "S::get"], 2);
        assert_eq!(no["status"], "inconclusive");
    }
}
