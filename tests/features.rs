//! End-to-end feature tests use FTLC on the original source, libclang for
//! typed extraction and both AnTT kernels for every successful assessment.
mod compiled;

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
    let proof = if want == "proved" {
        assert!(r.get("witness_evidence").is_none());
        Some(&r["evidence"])
    } else {
        assert!(r.get("evidence").is_none());
        if want == "refuted" {
            assert_eq!(r["witness_evidence"]["inputs"], r["example"]["inputs"]);
            assert!(
                r["witness_evidence"]["claim"]
                    .as_str()
                    .unwrap()
                    .starts_with("lox.checked_failure_")
            );
        }
        r.get("witness_evidence")
    };
    if let Some(proof) = proof {
        assert_eq!(proof["kernels"], json!(["new", "proved"]));
        let project = tmp
            .path()
            .join("check")
            .join(r["project"].as_str().unwrap());
        let log = fs::read_to_string(project.join("kernels.log")).unwrap();
        assert!(
            log.contains("axioms: none") && log.ends_with("passed\n"),
            "{log}"
        );
        assert!(log.contains(proof["claim"].as_str().unwrap()));
    }
    if want == "proved" && r.get("concurrency").is_none() {
        same_as_compiled(tmp.path(), rows);
    }
    r.clone()
}

fn same_as_compiled(dir: &Path, rows: &[Value]) {
    let file = dir.join("case.cpp");
    compiled::compare(&file, rows, &dir.join("check")).unwrap_or_else(|e| panic!("{e}"));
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

#[test]
#[ignore = "requires FTLC and AnTT"]
fn arrays_references_and_field_wise_initialization() {
    let code = r#"
struct Point { unsigned x, y; unsigned sum() const { return x + y; } };
struct Pair {
    unsigned first, second;
    Pair(unsigned a, unsigned b) : first(a), second(b) {}
};
//@ requires i < 4u
//@ returns p.x + 2u + a[i]
unsigned at(const unsigned (&a)[4], const Point &p, const unsigned &i) {
    unsigned b[2] = {1, 2};
    Point q{p.x, b[1]};
    Pair pair(q.sum(), a[i]);
    return pair.first + pair.second;
}
"#;
    let good = assess(code, "at", "proved");
    assert_eq!(good["given"].as_array().unwrap().len(), 4);
    assert_eq!(
        good["rule"]["contract"]["parameters"],
        json!(["a[0]", "a[1]", "a[2]", "a[3]", "i", "p.x"])
    );
    let weak = assess(&code.replace("i < 4u", "i <= 4u"), "at", "refuted");
    assert_eq!(weak["example"]["inputs"][4], 4);
    assert!(weak["example"].get("result").is_none());
    assert!(
        weak["example"]["violated"]
            .as_str()
            .unwrap()
            .contains("0..4")
    );
    let changed = assess(
        &code.replace("pair.first +", "pair.first -"),
        "at",
        "refuted",
    );
    assert_eq!(changed["rule"]["digest"], good["rule"]["digest"]);
    let tmp = tempfile::tempdir().unwrap();
    fs::write(tmp.path().join("case.cpp"), code).unwrap();
    let no = run(tmp.path(), &["model", "case.cpp", "--only", "at"], 2);
    assert_eq!(no["status"], "inconclusive");
}

#[test]
#[ignore = "requires FTLC and AnTT"]
fn safety_uses_the_evaluated_path_and_includes_unused_results() {
    let src = r#"
//@ returns i < 2u ? a[i] : 0u
unsigned pick(const unsigned (&a)[2], unsigned i) {
    return i < 2u ? a[i] : 0u;
}
"#;
    let r = assess(src, "pick", "proved");
    assert!(r["decisions"]["steps"].as_u64().unwrap() > 0);
    let bad = src.replace("return i", "unsigned unused = a[i]; return i");
    let e = assess(&bad, "pick", "refuted");
    assert_eq!(e["example"]["inputs"][2], 2);
    let or = "//@ returns x | y\nunsigned combine(unsigned x, unsigned y) { return y | x; }";
    let r = assess(or, "combine", "proved");
    assert!(r["decisions"]["steps"].as_u64().unwrap() > 0);
    let unchecked = "//@ returns x\nunsigned f(unsigned x){ unsigned b[2]; return b[0]; }";
    assess(unchecked, "f", "unknown");
}

#[test]
#[ignore = "requires FTLC and AnTT"]
fn local_updates_control_and_termination() {
    let src = r#"
//@ returns a[0] + a[2]
unsigned fold(const unsigned (&a)[4]) {
    unsigned s=a[0];
    for (unsigned i=1u; i<4u; ++i) {
        if (i == 1u) continue;
        if (i == 3u) break;
        s += a[i];
    }
    unsigned j = 1u;
    do { j--; } while (j != 0u);
    if (j) return 0u;
    unsigned b[2] = {};
    b[1] = s;
    return b[1];
}
"#;
    assess(src, "fold", "proved");
    assess(&src.replace("i == 1u", "i == 2u"), "fold", "refuted");
    let spin = "//@ returns x\nunsigned spin(unsigned x) { while (x) { } return x; }";
    let bad = assess(spin, "spin", "open");
    assert!(bad.get("bound_example").is_some());
    let inc = "//@ returns x+1u\nunsigned inc(unsigned x) { ++x; return x; }";
    assess(inc, "inc", "proved");
    let alias = "//@ returns x+1u\nunsigned inc(unsigned &x) { ++x; return x; }";
    assess(alias, "inc", "unknown");
}

#[test]
#[ignore = "requires FTLC and AnTT"]
fn induction_covers_the_whole_unsigned_range_and_checks_each_premise() {
    let src = r#"
//@ invariant i <= n && count == i
//@ decreases n - i
//@ returns n
unsigned tally(unsigned n) {
    unsigned count = 0u;
    for (unsigned i=0u; i<n; ++i) { ++count; }
    return count;
}
"#;
    let good = assess(src, "tally", "proved");
    assert_eq!(
        good["induction"]["universal"],
        json!(["lox_head_count", "lox_head_i"])
    );
    for (from, to, cause) in [
        ("count = 0u", "count = 1u", "initially"),
        ("++count", "count += 2u", "preserves"),
        ("decreases n - i", "decreases i", "strictly decreases"),
        ("i <= n && count == i", "i <= n", "exit implies result"),
    ] {
        let bad = assess(&src.replace(from, to), "tally", "open");
        assert!(
            bad["induction"]["failed"]["condition"]
                .as_str()
                .unwrap()
                .contains(cause),
            "{bad}"
        );
        assert!(bad.get("example").is_none());
    }
    assess(
        &src.replace("//@ decreases n - i\n", ""),
        "tally",
        "unknown",
    );
    assess(&src.replace("++count;", "break;"), "tally", "open");
}

#[test]
#[ignore = "requires FTLC and AnTT"]
fn arithmetic_checks_promotions_overflow_and_undefined_division() {
    let narrow = "//@ ensures result >= -128 && result < 128\nint f(signed char x){return x;}";
    assess(narrow, "f", "proved");
    let good = "//@ requires x < 2147483647\n//@ returns x + 1\nint f(int x){++x;return x;}";
    assess(good, "f", "proved");
    let overflow = assess(
        &good.replace("x < 2147483647", "x <= 2147483647"),
        "f",
        "refuted",
    );
    assert_eq!(overflow["example"]["inputs"], json!([2147483647]));
    let lower = "//@ requires x > (-2147483647-1)\n//@ returns x - 1\nint f(int x){--x;return x;}";
    assess(lower, "f", "proved");
    let underflow = assess(&lower.replace("x > ", "x >= "), "f", "refuted");
    assert_eq!(underflow["example"]["inputs"], json!([2147483648u32]));
    let divide = "//@ requires d != 0 && !(x == (-2147483647-1) && d == -1)\n//@ returns x / d\nint f(int x,int d){return x/d;}";
    assess(divide, "f", "proved");
    let min = assess(
        &divide.replace(" && !(x == (-2147483647-1) && d == -1)", ""),
        "f",
        "refuted",
    );
    assert!(
        min["message"]
            .as_str()
            .unwrap()
            .contains("x = -2147483648, d = -1"),
        "{min}"
    );
    let signed_rem = divide.replace("x / d", "x % d").replace("x/d", "x%d");
    assess(&signed_rem, "f", "proved");
    let rem_overflow = assess(
        &signed_rem.replace(" && !(x == (-2147483647-1) && d == -1)", ""),
        "f",
        "refuted",
    );
    assert_eq!(rem_overflow["example"]["inputs"], min["example"]["inputs"]);
    let bad = "//@ returns x * 2\nint f(int x){return x * 2;}";
    assert!(
        assess(bad, "f", "refuted")["message"]
            .as_str()
            .unwrap()
            .contains("multiplication")
    );
    let bad = "//@ returns -x\nlong long f(long long x){return -x;}";
    assert_eq!(
        assess(bad, "f", "refuted")["example"]["inputs"],
        json!([1u64 << 63])
    );
    let rem = "//@ requires d != 0u\n//@ returns x % d\nunsigned f(unsigned x, unsigned d){return x % d;}";
    assess(rem, "f", "proved");
    let zero = assess(&rem.replace("//@ requires d != 0u\n", ""), "f", "refuted");
    assert_eq!(zero["example"]["inputs"][1], 0);
}

#[test]
#[ignore = "requires FTLC and AnTT"]
fn variable_shifts_include_negative_counts_and_signed_fill() {
    let good =
        "//@ requires k >= 0 && k < 32\n//@ returns x >> k\nint f(int x, int k){return x >> k;}";
    assess(good, "f", "proved");
    let upper = assess(&good.replace("k < 32", "k <= 32"), "f", "refuted");
    assert_eq!(upper["example"]["inputs"][1], 32);
    let negative = assess(&good.replace("k >= 0 && ", ""), "f", "refuted");
    assert!(negative["example"]["inputs"][1].as_u64().unwrap() >= 1 << 31);
    let broken = assess(
        &good.replace("return x >> k", "return unsigned(x) >> k"),
        "f",
        "refuted",
    );
    assert_ne!(broken["example"]["result"], broken["example"]["expected"]);
}

fn group(dir: &Path, source: &str, names: &[&str]) -> Value {
    fs::write(dir.join("case.cpp"), source).unwrap();
    let mut cmd = vec!["assess", "case.cpp", "--out", "check"];
    for name in names {
        cmd.extend(["--only", name]);
    }
    let data = run(dir, &cmd, 0);
    let rows = data["functions"].as_array().unwrap();
    assert_eq!(rows.len(), names.len());
    for name in names {
        let row = rows.iter().find(|r| r["id"] == *name).unwrap();
        assert_eq!(row["verdict"], "proved");
        assert_eq!(row["evidence"]["kernels"], json!(["new", "proved"]));
    }
    same_as_compiled(dir, rows);
    data
}

#[test]
#[ignore = "requires FTLC and AnTT"]
fn template_instances_are_selected_and_reported_individually() {
    let tmp = tempfile::tempdir().unwrap();
    let source = include_str!("cpp/templates.cpp");
    let data = group(
        tmp.path(),
        source,
        &[
            "minof<unsigned int>",
            "R<unsigned int>::get",
            "keep<7>",
            "pick",
            "borrow",
        ],
    );
    let rows = data["functions"].as_array().unwrap();
    let caller = rows.iter().find(|r| r["id"] == "pick").unwrap();
    assert_eq!(
        caller["instances"],
        json!(["keep<7>", "minof<unsigned int>"])
    );
    run(tmp.path(), &["model", "case.cpp", "--only", "keep<7>"], 0);
    run(tmp.path(), &["model", "case.cpp", "--only", "keep<9>"], 2);
    assess(&source.replace("keep<7u>", "keep<6u>"), "pick", "refuted");
}

#[test]
#[ignore = "requires native FTLC with C++ library headers and AnTT"]
fn standard_sequence_laws_and_live_elements() {
    let tmp = tempfile::tempdir().unwrap();
    let source = include_str!("cpp/containers.cpp");
    let data = group(
        tmp.path(),
        source,
        &["pick", "view", "sizes", "work", "prefix"],
    );
    assert!(
        data["functions"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["id"] == "work")
            .unwrap()["given"]
            .to_string()
            .contains("allocations")
    );
    native(tmp.path());
    let oob = assess(&source.replace("i < 4u", "i <= 4u"), "view", "refuted");
    assert!(oob["message"].as_str().unwrap().contains("0..4"));
    let empty = assess(
        &source.replace("data.push_back(x);", "data.pop_back();"),
        "work",
        "refuted",
    );
    assert!(empty["message"].as_str().unwrap().contains("empty vector"));
    let extra = assess(&source.replace(" && i < 8u", ""), "prefix", "open");
    assert!(extra["message"].as_str().unwrap().contains("prefix"));
}

fn native(path: &Path) {
    let ft = std::env::var("FTLC").unwrap();
    let client = path.join("native");
    let build = Command::new(ft)
        .args(["-std=c++23", "-O3"])
        .arg(path.join("case.cpp"))
        .arg("-o")
        .arg(&client)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    assert!(Command::new(&client).status().unwrap().success());
}

#[test]
#[ignore = "requires native FTLC and AnTT"]
fn liveness_follows_aliases_release_move_and_early_returns() {
    let tmp = tempfile::tempdir().unwrap();
    let src = include_str!("cpp/ownership.cpp");
    let data = group(tmp.path(), src, &["alias", "two", "transfer", "give_back"]);
    native(tmp.path());
    for r in data["functions"].as_array().unwrap() {
        assert!(r["safety"].to_string().contains("released before return"));
        let code = tmp
            .path()
            .join("check")
            .join(r["project"].as_str().unwrap())
            .join("src/Code.antt");
        let text = fs::read_to_string(code).unwrap();
        assert!(
            text.contains("validAccess")
                && text.contains("validDelete")
                && text.contains("afterDelete")
        );
    }
    for (name, before, after, cause) in [
        (
            "alias",
            "delete p;",
            "delete p; delete q;",
            "delete must match",
        ),
        ("alias", "delete p;", "", "released before return"),
        ("two", "delete[] p;", "delete p;", "array form"),
        (
            "transfer",
            "return *observation;",
            "return *old;",
            "null pointer",
        ),
        (
            "transfer",
            "return *observation;",
            "current.reset(); return *observation;",
            "after deallocation",
        ),
        (
            "give_back",
            "return result;",
            "return *q;",
            "after deallocation",
        ),
    ] {
        let changed = if name == "give_back" {
            src.replace("delete q;\n    return result;", "delete q;\n    return *q;")
        } else {
            src.replace(before, after)
        };
        let failed = assess(&changed, name, "refuted");
        assert!(
            failed["example"]["violated"]
                .as_str()
                .unwrap()
                .contains(cause),
            "{failed}"
        );
    }
    let stale = "//@ returns x\nunsigned f(unsigned x) { const unsigned *p=nullptr; { unsigned n=x; p=&n; } { unsigned n=x; return *p;} }";
    let r = assess(stale, "f", "refuted");
    assert!(
        r["message"]
            .as_str()
            .unwrap()
            .contains("lifetime of a local")
    );
}

#[test]
#[ignore = "requires native FTLC with C++ library headers and AnTT"]
fn two_actors_publish_a_payload_without_a_race() {
    let src = include_str!("cpp/publication.cpp");
    let tmp = tempfile::tempdir().unwrap();
    fs::write(tmp.path().join("case.cpp"), src).unwrap();
    native(tmp.path());
    let good = assess(src, "receive", "proved");
    let graph = &good["concurrency"];
    assert_eq!(graph["allowed"], 2);
    assert_eq!(graph["variables"], json!(["saw_ready"]));
    assert_eq!(graph["cases"][0]["result"], 0);
    assert_eq!(graph["cases"][1]["result"], 42);
    assert_eq!(graph["events"][1]["order"], "release");
    assert_eq!(graph["events"][2]["order"], "acquire");
    for broken in [
        src.replace("order_release", "order_relaxed"),
        src.replace("order_acquire", "order_relaxed"),
        src.replace("    payload = 42u;\n", "")
            .replace("order_release);", "order_release);\n    payload = 42u;"),
    ] {
        // Never run an ill-defined program. Check its conflicting events.
        let bad = assess(&broken, "receive", "refuted");
        assert_eq!(bad["example"]["inputs"], json!([1]));
        assert!(
            bad["example"]["violated"]
                .as_str()
                .unwrap()
                .contains("data race on payload")
        );
        assert_eq!(bad["concurrency"]["cases"][1]["race"], true);
        assert!(bad["concurrency"]["cases"][1]["result"].is_null());
    }
    let wrong = assess(
        &src.replace("payload = 42u", "payload = 43u"),
        "receive",
        "refuted",
    );
    assert_eq!(wrong["example"]["result"], 43);
    assert_eq!(wrong["example"]["expected"], 42);
    assert_eq!(wrong["concurrency"]["cases"][1]["race"], false);
    assess(src, "receive", "proved");
}

#[test]
#[ignore = "requires native FTLC with C++ library headers and AnTT"]
fn two_actors_distinguish_memory_orders() {
    let src = include_str!("cpp/store_buffer.cpp");
    let tmp = tempfile::tempdir().unwrap();
    fs::write(tmp.path().join("case.cpp"), src).unwrap();
    native(tmp.path());
    let sc = assess(src, "right", "proved");
    let g = &sc["concurrency"];
    assert_eq!(g["allowed"], 3);
    assert_eq!(g["cases"][0]["admitted"], false);
    assert_eq!(g["cases"][0]["reads_from_store"], json!([0, 0]));
    let weak = src
        .replace(".store(1u)", ".store(1u, std::memory_order_relaxed)")
        .replace(".load()", ".load(std::memory_order_relaxed)");
    let both_zero = assess(&weak, "right", "refuted");
    assert_eq!(both_zero["concurrency"]["allowed"], 4);
    assert_eq!(both_zero["example"]["inputs"], json!([0, 0]));
    assert_eq!(both_zero["example"]["result"], 0);
    let ra = weak
        .replace(
            "1u, std::memory_order_relaxed",
            "1u, std::memory_order_release",
        )
        .replace(
            "load(std::memory_order_relaxed)",
            "load(std::memory_order_acquire)",
        );
    assert_eq!(assess(&ra, "right", "refuted")["concurrency"]["allowed"], 4);
    for broken in [
        src.replace("a.store(1u)", "a.store(1u, std::memory_order_relaxed)"),
        src.replace("a.store(1u)", "a.fetch_add(1u)"),
        src.replace("a.store(1u)", "a.store(0u); a.store(1u)"),
        src.replace("concurrent left", "concurrent right"),
        src.replace("//@ ensures", "//@ requires saw_a\n//@ ensures"),
    ] {
        let bad = assess(&broken, "right", "unknown");
        assert!(bad.get("witness_evidence").is_none());
    }
}

#[test]
#[ignore = "requires FTLC and both AnTT kernels"]
fn verify_assessments_rebuilds_positive_and_negative_evidence() {
    use sha2::{Digest, Sha256};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let header = dir.join("value.h");
    fs::write(&header, "#define OFFSET 7u\n").unwrap();
    let source = r#"#include "value.h"
//@ returns x + 7u
unsigned good(unsigned x) { return x + OFFSET; }
//@ returns x
unsigned bad(unsigned x) { return x + 1u; }
"#;
    fs::write(dir.join("case.cpp"), source).unwrap();
    let build = dir.join("saved");
    let assess = ["assess", "case.cpp", "--out", "saved"];
    let verify = ["verify", "case.cpp", "saved"];
    let saved = run(dir, &assess, 1);
    assert_eq!(saved["functions"][0]["verdict"], "proved");
    assert_eq!(saved["functions"][1]["verdict"], "refuted");
    assert!(saved["unit"]["sha256"].is_string());
    assert!(saved["inputs"]["value.h"].is_string());
    let replay = run(dir, &verify, 1);
    assert_eq!(replay["verified"], "saved");
    assert_eq!(replay["verdicts"], saved["verdicts"]);
    let report = build.join("report.json");
    let saved_bytes = fs::read(&report).unwrap();
    let write =
        |value: &Value| fs::write(&report, serde_json::to_vec_pretty(value).unwrap()).unwrap();
    let reject = |why: &str| {
        let fail = run(dir, &verify, 2);
        assert_eq!(fail["status"], "inconclusive");
        assert!(fail["error"].as_str().unwrap().contains(why), "{fail}");
    };
    let extra = build.join("other");
    fs::write(&extra, b"unexpected").unwrap();
    reject("inventory");
    fs::remove_file(extra).unwrap();
    let unit = build.join("unit.o");
    let original = fs::read(&unit).unwrap();
    fs::write(&unit, b"changed").unwrap();
    reject("unit changed");
    fs::write(unit, original).unwrap();
    let mut missing = saved.clone();
    missing["functions"].as_array_mut().unwrap().pop();
    write(&missing);
    reject("inventory");
    write(&saved);
    let mut moved = saved.clone();
    moved["functions"][0]["project"] = json!("../saved/goal-0");
    write(&moved);
    reject("mismatched assessment project");
    write(&saved);
    let witness = build.join("goal-1/src/Goals.antt");
    let original = fs::read_to_string(&witness).unwrap();
    let forgery = original.replace(") Word.off\n", ") Word.on\n");
    assert_ne!(forgery, original);
    fs::write(&witness, &forgery).unwrap();
    reject("files changed");
    // Changing the stored digest too cannot make it agree with the source.
    let mut forged = saved.clone();
    forged["functions"][1]["witness_evidence"]["sha256"]["src/Goals.antt"] =
        json!(format!("{:x}", Sha256::digest(forgery)));
    write(&forged);
    reject("differs from the fresh check");
    fs::write(&witness, &original).unwrap();
    let log = build.join("goal-0/kernels.log");
    let original = fs::read_to_string(&log).unwrap();
    let fake = original.replace("kernel: proved", "kernel: new");
    fs::write(&log, &fake).unwrap();
    let mut forged = saved.clone();
    forged["functions"][0]["evidence"]["sha256"]["kernels.log"] =
        json!(format!("{:x}", Sha256::digest(fake)));
    write(&forged);
    reject("kernel: proved");
    fs::write(log, original).unwrap();
    write(&saved);
    fs::write(dir.join("case.cpp"), format!("{source}\n")).unwrap();
    reject("source changed");
    fs::write(dir.join("case.cpp"), source).unwrap();
    fs::write(&header, "#define OFFSET 8u\n").unwrap();
    reject("missing fresh evidence");
    fs::write(header, "#define OFFSET 7u\n").unwrap();
    assert_eq!(run(dir, &verify, 1)["verified"], "saved");
    assert_eq!(fs::read(report).unwrap(), saved_bytes);

    run(
        dir,
        &["assess", "case.cpp", "--only", "good", "--out", "positive"],
        0,
    );
    let replay = run(
        dir,
        &["verify", "case.cpp", "positive", "--only", "good"],
        0,
    );
    assert_eq!(replay["status"], "checked");
    assert_eq!(replay["verified"], "positive");
    assert_eq!(replay["commit_known"], replay["lox"]["commit"].is_string());
    assert_eq!(
        run(dir, &["verify", "case.cpp", "positive"], 2)["status"],
        "inconclusive"
    );
}

#[test]
#[ignore = "requires FTLC and both AnTT kernels"]
fn safety_is_a_separate_claim_including_for_void_functions() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let code = r#"
//@ requires k < 32u
//@ safe
void update(unsigned k) {
    if (k == 0u) return;
    unsigned v = 1u << k;
}
//@ safe
void cleanup() {
    unsigned *p = new unsigned(7u);
    delete p;
}
//@ returns x
unsigned different(unsigned x) { return x + 1u; }
"#;
    let update = assess(code, "update", "proved");
    assert_eq!(update["scope"], "safety");
    assert_eq!(update["evidence"]["claim"], "lox.checked_subject_safety");
    assert!(update["rule"]["contract"]["output"].is_null());
    assert!(
        update["given"]
            .as_array()
            .unwrap()
            .contains(&json!("requires k < 32u"))
    );
    let wide = assess(&code.replace("k < 32u", "k <= 32u"), "update", "refuted");
    assert_eq!(wide["example"]["inputs"], json!([32]));
    assess(code, "cleanup", "proved");
    let leak = assess(&code.replace("delete p;", ""), "cleanup", "refuted");
    assert_eq!(leak["example"]["inputs"], json!([]));
    assert!(
        leak["example"]["violated"]
            .as_str()
            .unwrap()
            .contains("must be released before return")
    );
    let bad = assess(code, "different", "refuted");
    assert_eq!(bad["scope"], "result_and_safety");
    fs::write(dir.join("case.cpp"), code).unwrap();
    let safe = run(
        dir,
        &[
            "assess",
            "case.cpp",
            "--only",
            "different",
            "--safety-only",
            "--out",
            "safety",
        ],
        0,
    );
    let row = &safe["functions"][0];
    assert_eq!(row["scope"], "safety");
    assert_ne!(row["rule"]["digest"], bad["rule"]["digest"]);
    assert_eq!(
        row["asked"],
        json!(["all evaluated operations are defined"])
    );
    let goals = fs::read_to_string(dir.join("safety/goal-0/src/Goals.antt")).unwrap();
    assert!(goals.contains("Code.safe_subject_safety"));
    assert!(!goals.contains("Spec.subject_safety"));
    let verified = run(
        dir,
        &[
            "verify",
            "case.cpp",
            "safety",
            "--only",
            "different",
            "--safety-only",
        ],
        0,
    );
    assert_eq!(verified["verified"], "safety");
    run(
        dir,
        &["verify", "case.cpp", "safety", "--only", "different"],
        2,
    );
    run(dir, &["model", "case.cpp", "--only", "cleanup"], 2);
    run(
        dir,
        &["model", "case.cpp", "--only", "different", "--safety-only"],
        2,
    );
    assess(
        &code.replace("//@ safe", "//@ safe\n//@ returns 1u"),
        "cleanup",
        "unknown",
    );
}

#[test]
#[ignore = "requires FTLC and both AnTT kernels"]
fn zero_argument_claims_and_reverse_round_trip() {
    let src = r#"
//@ returns 5u
unsigned five() { return 2u + 3u; }
//@ ensures result == 0u
unsigned six() { return 6u; }
//@ ensures result
bool yes() { return true; }
"#;
    let good = assess(src, "five", "proved");
    assert_eq!(good["rule"]["contract"]["inputs"], json!([]));
    let bad = assess(src, "six", "refuted");
    assert_eq!(bad["witness_evidence"]["inputs"], json!([]));
    assert_eq!(bad["example"]["result"], 6);
    assess(src, "yes", "proved");
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(dir.join("case.cpp"), src).unwrap();
    run(
        dir,
        &["model", "case.cpp", "--only", "five", "--out", "model"],
        0,
    );
    run(
        dir,
        &["build", "model/src/Code.antt", "--out", "compiled"],
        0,
    );
    let code = fs::read_to_string(dir.join("compiled/generated.cpp")).unwrap();
    assert!(code.contains("five()"));
}

#[test]
#[ignore = "requires FTLC, deliberately no kernels"]
fn inventory_preserves_editor_locations_and_makes_no_proof_claim() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(dir.join("attrs.h"),"#define FAST inline __attribute__((always_inline))\nFAST unsigned foreign(unsigned x){return x;}\n").unwrap();
    let code = r#"#include "attrs.h"
// non-ASCII prefix π
//@ returns x
FAST unsigned value(unsigned x) { return x; }
unsigned by(unsigned x, unsigned y) { return x/y; }
void release(unsigned i) { unsigned *p = new unsigned(i); delete p; }
unsigned indirect(unsigned *p) { return *p; }
"#;
    fs::write(dir.join("case.cpp"), code).unwrap();
    let outline = run(dir, &["functions", "case.cpp"], 0);
    let rows = outline["functions"].as_array().unwrap();
    assert_eq!(rows.len(), 4);
    let item = &rows[0];
    assert_eq!(item["id"], "value");
    assert_eq!(item["rules"], json!(["returns x"]));
    let range = |name: &str| {
        let r = &item[name];
        &code[r[0].as_u64().unwrap() as usize..r[1].as_u64().unwrap() as usize]
    };
    assert_eq!(range("nameBytes"), "value");
    assert!(range("bytes").starts_with("FAST unsigned value"));
    let out = Command::new(env!("CARGO_BIN_EXE_lox"))
        .current_dir(dir)
        .env("ANTT", dir.join("absent"))
        .env("ANTT_CORE", dir.join("absent-core"))
        .env_remove("ANTT_CONTAINER")
        .env_remove("LOX_ANTT_IMAGE")
        .args(["coverage", "case.cpp", "--out", "scan", "--json"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    let data: Value = serde_json::from_slice(&out.stdout).unwrap();
    let saved: Value =
        serde_json::from_slice(&fs::read(dir.join("scan/coverage.json")).unwrap()).unwrap();
    assert_eq!(saved, data);
    assert_eq!(fs::read_dir(dir.join("scan")).unwrap().count(), 1);
    assert_eq!(data["format"], "lox-coverage-1");
    assert_eq!(data["proof"], false);
    assert_eq!(
        data["counts"],
        json!({"word":1,"conditional":1,"safety":1,"state":0,"some_inputs":0,"unsupported":1})
    );
    assert!(
        data["rows"][1]["obligations"][0]
            .as_str()
            .unwrap()
            .contains("divisor")
    );
    assert!(data["rows"][3]["word_error"].is_string());
    for row in data["rows"].as_array().unwrap() {
        assert!(row.get("verdict").is_none() && row.get("evidence").is_none());
    }
    assert_eq!(
        run(dir, &["coverage", "case.cpp", "--only", "value"], 0)["definitions"],
        1
    );
    run(dir, &["coverage", "case.cpp", "--only", "missing"], 2);
    run(dir, &["coverage", "case.cpp", "--out", "scan"], 2);
}

#[test]
#[ignore = "requires native FTLC and AnTT"]
fn constructor_fields_belong_to_the_new_object() {
    let code = r#"
struct Frame {
    unsigned val, cached;
    Frame(unsigned x) : val(x), cached(val + 1u) {}
    //@ returns x + 1u
    unsigned make(unsigned x) const {
        unsigned prior = val;
        Frame copy(x);
        return copy.cached;
    }
};
//@ returns x + 1u
unsigned make(unsigned x) { Frame temp(x); return temp.cached; }
int main() {
    Frame outer(8u);
    return outer.make(3u) == 4u && make(3u) == 4u ? 0 : 1;
}
"#;
    let tmp = tempfile::tempdir().unwrap();
    group(tmp.path(), code, &["Frame::make", "make"]);
    native(tmp.path());
    let wrong = assess(
        &code.replacen("returns x + 1u", "returns this->val + 1u", 1),
        "Frame::make",
        "refuted",
    );
    let args = wrong["example"]["inputs"].as_array().unwrap();
    assert_ne!(args[0], args[1]);
    let prior = assess(
        &code.replace("val(x), cached(val + 1u)", "val(cached), cached(x)"),
        "Frame::make",
        "unknown",
    );
    assert!(
        prior["message"]
            .as_str()
            .unwrap()
            .contains("read before initialization"),
        "{prior}"
    );
}

#[test]
#[ignore = "requires native FTLC and AnTT"]
fn unique_owner_updates_respect_argument_evaluation_and_previous_storage() {
    let tmp = tempfile::tempdir().unwrap();
    let src = include_str!("cpp/owner_updates.cpp");
    group(
        tmp.path(),
        src,
        &["reset_self", "replace", "self_move", "exchange"],
    );
    native(tmp.path());
    for (name, old, new, message) in [
        (
            "replace",
            "return *current;",
            "return *previous;",
            "after deallocation",
        ),
        (
            "reset_self",
            "p.reset(p.release());",
            "p.reset(p.get());",
            "after deallocation",
        ),
        (
            "exchange",
            "q = nullptr;\n    return *p;",
            "q = nullptr;\n    return *q;",
            "null pointer",
        ),
        (
            "self_move",
            "p = std::move(p);\n    return *p;",
            "p.release();\n    return x;",
            "must be released",
        ),
    ] {
        let bad = assess(&src.replace(old, new), name, "refuted");
        assert!(
            bad["example"]["violated"]
                .as_str()
                .unwrap()
                .contains(message),
            "{bad}"
        );
    }
}

#[test]
#[ignore = "requires native FTLC and AnTT"]
fn updates_apply_to_local_members_and_live_sequence_elements() {
    let tmp = tempfile::tempdir().unwrap();
    let source = include_str!("cpp/updates.cpp");
    group(tmp.path(), source, &["change", "add_at", "append"]);
    native(tmp.path());
    let changed = assess(
        &source.replace("++p.second;", "++p.first;"),
        "change",
        "refuted",
    );
    assert_ne!(changed["example"]["result"], changed["example"]["expected"]);
    for (target, old, new, reason) in [
        ("add_at", "i < 2u", "i <= 2u", "0..2"),
        ("append", "--data[1];", "--data[2];", "0..2"),
        (
            "append",
            "data.front() += 2u;",
            "data.clear(); data.front() += 2u;",
            "write an empty",
        ),
    ] {
        let bad = assess(&source.replace(old, new), target, "refuted");
        assert!(
            bad["example"]["violated"]
                .as_str()
                .unwrap()
                .contains(reason),
            "{bad}"
        );
    }
    let unsupported = assess(
        "#include <span>\n//@ returns x\nunsigned put(std::span<unsigned,2> a,unsigned x){a[0]=x;return a[0];}",
        "put",
        "unknown",
    );
    assert!(
        unsupported["message"]
            .as_str()
            .unwrap()
            .contains("only local"),
        "{unsupported}"
    );
}

#[test]
#[ignore = "requires native FTLC and AnTT"]
fn receiver_postconditions_join_each_return_and_keep_the_entry_snapshot() {
    let tmp = tempfile::tempdir().unwrap();
    let source = include_str!("cpp/state.cpp");
    let group = group(
        tmp.path(),
        source,
        &[
            "Counter::assign",
            "Counter::clear",
            "Counter::advance",
            "Counter::tick",
        ],
    );
    native(tmp.path());
    let row = group["functions"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["id"] == "Counter::advance")
        .unwrap();
    assert_eq!(row["scope"], "state_and_safety");
    assert_eq!(
        row["rule"]["contract"]["writes"],
        json!(["this->n", "this->seen"])
    );
    let project = tmp
        .path()
        .join("check")
        .join(row["project"].as_str().unwrap());
    let terms = fs::read_to_string(project.join("src/Code.antt")).unwrap();
    assert!(terms.contains("updated_1") && terms.contains("updated_2"));
    run(
        tmp.path(),
        &["model", "case.cpp", "--only", "Counter::advance"],
        2,
    );
    let bad = assess(
        &source.replace(
            "n = 0u;\n            return n;",
            "seen = 0u; n = 0u;\n            return n;",
        ),
        "Counter::advance",
        "refuted",
    );
    assert_eq!(bad["example"]["inputs"][0], 1);
    assert_ne!(bad["example"]["inputs"][2], 0);
    assert_eq!(
        bad["example"]["after"],
        json!({"this->n":0, "this->seen":0})
    );
    let bad = assess(
        &source.replace("clear() { n = 0u; }", "clear() { n = 1u; }"),
        "Counter::clear",
        "refuted",
    );
    assert!(bad["example"]["result"].is_null());
    assert_eq!(bad["example"]["after"]["this->n"], 1);
    let bad = assess(
        &source.replace("this->n += 1u;", "this->n += 2u;"),
        "Counter::tick",
        "refuted",
    );
    let n = bad["example"]["inputs"][0].as_u64().unwrap();
    assert!(n < 100);
    assert_eq!(bad["example"]["after"]["this->n"], n + 2);
    for (from, to, reason) in [
        (
            "assign(unsigned n)",
            "assign(const unsigned& n)",
            "passed by value",
        ),
        ("this->n == n", "this->other == n", "unavailable field"),
        (
            "this->n == n",
            "lox_final_1 == n",
            "reserved contract alias",
        ),
        (
            "ensures this->n == n",
            "requires old(this->n) == n\n    //@ ensures this->n == n",
            "only valid in a postcondition",
        ),
    ] {
        let unknown = assess(&source.replace(from, to), "Counter::assign", "unknown");
        assert!(
            unknown["message"].as_str().unwrap().contains(reason),
            "{unknown}"
        );
    }
}

#[test]
#[ignore = "requires FTLC"]
fn compile_time_constants_have_closed_initializers() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let header = r#"
const unsigned WIDTH = 5u;
struct Flags {
    static constexpr unsigned TOP = 1u << (WIDTH - 1u);
    static unsigned bit(unsigned x) { return x & TOP; }
};
"#;
    fs::write(dir.join("case.cpp"), header).unwrap();
    run(dir, &["model", "case.cpp", "--only", "Flags::bit"], 0);
    for declaration in [
        "unsigned read(); const unsigned WIDTH = read();",
        "unsigned live = 5u; const unsigned WIDTH = live;",
        "volatile unsigned live = 5u; const unsigned WIDTH = live;",
        "const unsigned WIDTH = WIDTH;",
    ] {
        let src = header
            .replace("const unsigned WIDTH = 5u;", declaration)
            .replace("static constexpr unsigned TOP = 1u << (WIDTH - 1u);", "")
            .replace("x & TOP", "x & WIDTH");
        fs::write(dir.join("case.cpp"), src).unwrap();
        let unsupported = run(dir, &["coverage", "case.cpp", "--only", "Flags::bit"], 0);
        let row = &unsupported["rows"][0];
        assert_eq!(row["model"], "unsupported", "{row}");
        let why = row["word_error"].as_str().unwrap();
        assert!(
            why.contains("constant")
                || why.contains("unsupported reference")
                || why.contains("volatile"),
            "{row}"
        );
        run(dir, &["model", "case.cpp", "--only", "Flags::bit"], 2);
    }
}

#[test]
#[ignore = "requires native FTLC and AnTT"]
fn range_for_uses_live_items_stop_conditions_and_a_checked_prefix() {
    let source = include_str!("cpp/ranges.cpp");
    let tmp = tempfile::tempdir().unwrap();
    group(
        tmp.path(),
        source,
        &["revisit", "reduce", "first", "count", "literals", "named"],
    );
    native(tmp.path());
    let bad = assess(
        &source.replace("a[1] = 7u", "a[2] = 7u"),
        "revisit",
        "refuted",
    );
    assert_ne!(bad["example"]["result"], bad["example"]["expected"]);
    let limit = assess(
        &source.replace("xs.size() <= 8u", "xs.size() <= 9u"),
        "count",
        "open",
    );
    assert_eq!(limit["bound_example"]["inputs"][0], 9);
    assert_eq!(
        limit["witness_evidence"]["kernels"],
        json!(["new", "proved"])
    );
    let invalidated = assess(
        &source.replace("answer = v;", "xs.push_back(1u); answer = v;"),
        "first",
        "open",
    );
    assert!(
        invalidated["message"]
            .as_str()
            .unwrap()
            .contains("during iteration"),
        "{invalidated}"
    );
    let by_ref = assess(
        &source.replace("auto value : a", "auto& value : a"),
        "revisit",
        "unknown",
    );
    assert!(
        by_ref["message"].as_str().unwrap().contains("scalar value"),
        "{by_ref}"
    );
}

#[test]
#[ignore = "requires FTLC and AnTT"]
fn guarded_assignment_joins_only_the_updated_value_and_guards_the_rhs() {
    let source = r#"
//@ returns k < 32u ? (1u << k) : fallback
unsigned choose(unsigned k, unsigned fallback) {
    unsigned m = fallback;
    const unsigned& alias = m;
    for (unsigned i = 0u; i < 1u; ++i)
        if (k < 32u) m = 1u << k;
    return alias;
}
"#;
    assess(source, "choose", "proved");
    let bad = assess(
        &source.replace("if (k < 32u)", "if (k <= 32u)"),
        "choose",
        "refuted",
    );
    assert_eq!(bad["example"]["inputs"][0], 32);
    assert!(
        bad["example"]["violated"]
            .as_str()
            .unwrap()
            .contains("shift")
    );
}

#[test]
#[ignore = "requires native FTLC and AnTT"]
fn reference_binding_distinguishes_temporary_storage_and_live_aliases() {
    let tmp = tempfile::tempdir().unwrap();
    let example = include_str!("cpp/references.cpp");
    group(
        tmp.path(),
        example,
        &["snapshot", "direct", "additive", "widened"],
    );
    native(tmp.path());
    let r = assess(
        &example.replace("snapshot(int value)", "snapshot(unsigned value)"),
        "snapshot",
        "refuted",
    );
    assert_eq!(r["example"]["result"], 42);
    assert_ne!(r["example"]["expected"], 42);
    for (stmt, reason) in [
        (
            "const unsigned *p = nullptr; { const unsigned& copy = x + 1u; p = &copy; } return *p;",
            "outside the lifetime",
        ),
        (
            "unsigned *p = nullptr; auto q = &*p; return x;",
            "null pointer",
        ),
        (
            "unsigned *p = new unsigned(x); delete p; auto q = &*p; return x;",
            "after deallocation",
        ),
    ] {
        let src = format!("//@ safe\nunsigned f(unsigned x) {{ {stmt} }}\n");
        let bad = assess(&src, "f", "refuted");
        assert!(
            bad["example"]["violated"]
                .as_str()
                .unwrap()
                .contains(reason),
            "{bad}"
        );
    }
}

#[test]
#[ignore = "requires FTLC"]
fn persistent_storage_and_unmodeled_scope_exit_actions_are_not_automatic_words() {
    let tmp = tempfile::tempdir().unwrap();
    let src = r#"
void clean(unsigned*);
unsigned calls() { thread_local unsigned x = 0; ++x; return x; }
unsigned retained() { static unsigned x = 0; ++x; return x; }
unsigned hook(unsigned x) {
    __attribute__((cleanup(clean))) unsigned y = x;
    return y;
}
"#;
    fs::write(tmp.path().join("case.cpp"), src).unwrap();
    for (name, reason) in [
        ("calls", "automatic local"),
        ("retained", "automatic local"),
        ("hook", "cleanup"),
    ] {
        let data = run(tmp.path(), &["coverage", "case.cpp", "--only", name], 0);
        let row = &data["rows"][0];
        assert_eq!(row["model"], "unsupported", "{row}");
        assert!(
            row["word_error"].as_str().unwrap().contains(reason),
            "{row}"
        );
        run(tmp.path(), &["model", "case.cpp", "--only", name], 2);
    }
}

#[test]
#[ignore = "requires FTLC and AnTT"]
fn attributes_that_change_a_return_are_not_ignored() {
    let tmp = tempfile::tempdir().unwrap();
    let refused = r#"
[[noreturn]] unsigned never(unsigned x) { return x; }
__attribute__((noreturn)) unsigned gnu(unsigned x) { return x; }
[[noreturn]] unsigned earlier(unsigned x);
unsigned earlier(unsigned x) { return x; }
unsigned caller(unsigned x) { return never(x); }
struct Cell {
    unsigned n;
    [[noreturn]] unsigned get() const { return n; }
};
struct Box {
    unsigned n;
    [[noreturn]] Box(unsigned x) : n(x) {}
};
unsigned built(unsigned x) { Box b(x); return b.n; }
__attribute__((weak)) unsigned replaceable(unsigned x) { return x; }
"#;
    fs::write(tmp.path().join("case.cpp"), refused).unwrap();
    for (name, reason) in [
        ("never", "noreturn"),
        ("gnu", "noreturn"),
        ("earlier", "noreturn"),
        ("caller", "noreturn"),
        ("Cell::get", "noreturn"),
        ("built", "noreturn"),
        ("replaceable", "weak"),
    ] {
        let data = run(tmp.path(), &["coverage", "case.cpp", "--only", name], 0);
        let row = &data["rows"][0];
        assert_eq!(row["model"], "unsupported", "{row}");
        assert!(
            row["word_error"].as_str().unwrap().contains(reason),
            "{row}"
        );
    }
    // A safety claim must not bypass the check either.
    assess(
        "//@ safe\n[[noreturn]] void f(unsigned x) { unsigned y = x; }\n",
        "f",
        "unknown",
    );
    assess(
        "//@ returns x\n[[nodiscard, gnu::always_inline]] inline unsigned f([[maybe_unused]] unsigned x) { return x; }\n",
        "f",
        "proved",
    );
}

#[test]
#[ignore = "requires native FTLC and AnTT"]
fn switches_enumerations_and_compiler_functions() {
    let tmp = tempfile::tempdir().unwrap();
    let [switches, enumerations, builtins] = [
        include_str!("cpp/switches.cpp"),
        include_str!("cpp/enumerations.cpp"),
        include_str!("cpp/builtins.cpp"),
    ];
    let names = [
        "choose",
        "runs_on",
        "default_first",
        "in_a_loop",
        "by_character",
        "by_long",
        "scopes",
        "no_default",
        "marked",
    ];
    group(tmp.path(), switches, &names);
    native(tmp.path());
    let names = [
        "rank",
        "sign",
        "below_zero",
        "promoted",
        "lowest",
        "ordered",
        "Lamp::set",
        "Lamp::bright",
        "listed",
    ];
    let dir = tempfile::tempdir().unwrap();
    group(dir.path(), enumerations, &names);
    native(dir.path());
    let names = [
        "lowest",
        "leading",
        "lowest_long",
        "leading_long",
        "ones",
        "single",
        "reversed",
        "restored",
        "clamp",
        "in_part",
        "short_circuit",
    ];
    let dir = tempfile::tempdir().unwrap();
    let data = group(dir.path(), builtins, &names);
    native(dir.path());
    // A result for some inputs says for which.
    let rows = data["functions"].as_array().unwrap();
    for (name, given) in [
        ("in_part", "requires x < 8u"),
        ("short_circuit", "requires x != 3u"),
    ] {
        let row = rows.iter().find(|r| r["id"] == name).unwrap();
        assert_eq!(row["given"], json!([given]));
    }
    // The reason is empty if the function returns a wrong result.
    for (source, name, old, new, reason) in [
        (
            switches,
            "choose",
            "case 2: return 7",
            "case 3: return 7",
            "",
        ),
        (
            switches,
            "runs_on",
            "++y; [[fallthrough]];",
            "++y; break;",
            "",
        ),
        (
            switches,
            "default_first",
            "case 1: ++y; break;",
            "case 1: ++y;",
            "",
        ),
        (
            switches,
            "in_a_loop",
            "case 0: continue;",
            "case 0: break;",
            "",
        ),
        (switches, "by_long", "case 1ul << 32:", "case 0:", ""),
        (switches, "scopes", "case 4: x += y;", "case 4: x -= y;", ""),
        (
            switches,
            "no_default",
            "requires x <= 1u",
            "requires x <= 2u",
            "must return one",
        ),
        (
            switches,
            "marked",
            "requires x < 3u",
            "requires x < 4u",
            "unreachable code",
        ),
        (
            enumerations,
            "rank",
            "requires c <= 1 || c == 9",
            "requires c <= 9",
            "must return one",
        ),
        (
            enumerations,
            "sign",
            "_cast<Color>(-2)",
            "_cast<Color>(-1)",
            "",
        ),
        (enumerations, "below_zero", "s == -1", "s == light", ""),
        (enumerations, "ordered", "return a < b", "return a <= b", ""),
        (
            enumerations,
            "Lamp::set",
            "? Color::blue",
            "? Color::green",
            "",
        ),
        (
            builtins,
            "lowest",
            "//@ requires x != 0u\n",
            "",
            "nonzero argument",
        ),
        (
            builtins,
            "leading",
            "return __builtin_clz(x)",
            "return __builtin_ctz(x)",
            "",
        ),
        (builtins, "ones", "popcount(x & 15)", "popcount(x & 31)", ""),
        (builtins, "reversed", "bswap32(x)", "bswap32(x + 1)", ""),
        (
            builtins,
            "clamp",
            "expect(x < 10, 1)",
            "expect(x < 9, 1)",
            "",
        ),
        // An error within the model comes before an input outside of it.
        (
            &builtins.replace("//@ requires x < 8u\n", ""),
            "in_part",
            "return x * 2",
            "return x * 3",
            "",
        ),
    ] {
        assert!(source.contains(old), "{old}");
        let row = assess(&source.replacen(old, new, 1), name, "refuted");
        let violated = row["example"]["violated"].as_str().unwrap_or_default();
        assert!(
            violated.contains(reason) && violated.is_empty() == reason.is_empty(),
            "{row}"
        );
    }
    for (name, old, new, input) in [
        ("in_part", "requires x < 8u", "requires x < 9u", 8),
        ("short_circuit", "requires x != 3u", "requires x < 9u", 3),
    ] {
        assert!(builtins.contains(old));
        let row = assess(&builtins.replacen(old, new, 1), name, "open");
        assert_eq!(row["bound_example"]["inputs"], json!([input]));
        let message = row["message"].as_str().unwrap();
        assert!(
            message.contains("outside of the model: volatile local"),
            "{row}"
        );
    }
}
