//! Live tests with the real compiler, elaborator and both kernels.
mod compiled;

use serde_json::{Value, json};
use std::{
    env, fs,
    io::{Seek, Write},
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

fn lox(dir: &Path, args: &[&str], expected: i32) -> Value {
    json_output(
        Command::new(env!("CARGO_BIN_EXE_lox"))
            .current_dir(dir)
            .args(args)
            .arg("--json"),
        expected,
    )
}

fn json_output(cmd: &mut Command, expected: i32) -> Value {
    let p = cmd.output().unwrap();
    assert_eq!(
        p.status.code(),
        Some(expected),
        "{cmd:?}\n{}{}",
        String::from_utf8_lossy(&p.stdout),
        String::from_utf8_lossy(&p.stderr)
    );
    serde_json::from_slice(&p.stdout).unwrap()
}

fn ftlc() -> Command {
    Command::new(env::var_os("FTLC").expect("run make lox-test"))
}

#[test]
#[ignore = "requires FTLC and AnTT"]
fn rox_editor_verifies_the_current_buffer_and_recovers_after_repair() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let file = dir.join("volume.cpp");
    let good = include_str!("../editors/vscode/example/volume.cpp");
    let edit = good.replacen("return 100u;", "return 99u;", 1);
    assert_ne!(edit, good);

    // The outline must describe the unsaved UTF-8 buffer, even if the disk
    // file has a different function. The adapter sends a snapshot to assess.
    fs::write(&file, "unsigned stale(unsigned x) { return x; }").unwrap();
    let buffer = format!("// Δ\n{good}");
    let mut input = tempfile::tempfile().unwrap();
    input.write_all(buffer.as_bytes()).unwrap();
    input.rewind().unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_lox"))
        .current_dir(dir)
        .args(["functions", "volume.cpp", "--stdin", "--json"])
        .stdin(Stdio::from(input))
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let outline: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(outline["format"], "lox-functions-1");
    assert_eq!(outline["proof"], false);
    let first = &outline["functions"][0];
    assert_eq!(first["id"], "limit");
    let [start, end]: [usize; 2] = serde_json::from_value(first["nameBytes"].clone()).unwrap();
    assert_eq!(&buffer[start..end], "limit");
    assert_eq!(outline["functions"][1]["id"], "main");

    let check = |text: &str, folder: &str, exit: i32| {
        fs::write(&file, text).unwrap();
        // Keep --out relative. The Intel FTLC runner requires an absolute -o.
        let report = lox(
            dir,
            &["assess", "volume.cpp", "--only", "limit", "--out", folder],
            exit,
        );
        assert_eq!(report["format"], "lox-assessment-1");
        assert_eq!(report["lox"]["version"], env!("CARGO_PKG_VERSION"));
        let commit = &report["lox"]["commit"];
        assert!(commit.is_null() || commit.as_str().is_some_and(|c| c.len() == 40));
        assert_eq!(report["verdicts"]["format"], "verdicts-1");
        assert_eq!(report["functions"].as_array().unwrap().len(), 1);
        assert_eq!(report["functions"][0]["id"], "limit");
        assert_eq!(report["source"], report["inputs"]["volume.cpp"]);
        report
    };
    let before = check(&buffer, "before", 0);
    assert_eq!(before["source"], outline["source"]);
    let changed = check(&format!("// Δ\n{edit}"), "edited", 1);
    assert_ne!(changed["source"], before["source"]);
    let row = &changed["functions"][0];
    assert_eq!(row["verdict"], "refuted");
    assert_eq!(row["example"]["inputs"], serde_json::json!([101]));
    assert_eq!(row["example"]["observed"], 99);
    assert_eq!(row["example"]["expected"], 100);
    assert!(row.get("evidence").is_none());
    let restored = check(&buffer, "restored", 0);
    assert_eq!(before["verdicts"], restored["verdicts"]);
    if let Some(rox) = env::var_os("LOX_TEST_ROX") {
        check_rox_reports(dir, Path::new(&rox), "limit");
    }
    for report in [before, restored] {
        let row = &report["functions"][0];
        assert_eq!(row["verdict"], "proved");
        assert_eq!(
            row["evidence"]["kernels"],
            serde_json::json!(["new", "proved"])
        );
        assert!(row["evidence"]["sha256"]["kernels.log"].is_string());
    }
}

/// Rox compares reports that say which Lox made them. It withholds a proof of
/// an inline contract from any other one, since versions before 0.1.1 could
/// misread a contract. Portable verdicts cannot name the Lox.
fn check_rox_reports(dir: &Path, rox: &Path, function: &str) {
    for state in ["before", "edited", "restored"] {
        let folder = dir.join(state);
        let mut report: Value =
            serde_json::from_slice(&fs::read(folder.join("report.json")).unwrap()).unwrap();
        let save = |name: &str, value: &Value| {
            fs::write(folder.join(name), serde_json::to_vec(value).unwrap()).unwrap();
        };
        save("verdicts.json", &report["verdicts"]);
        let lox = report.as_object_mut().unwrap().remove("lox").unwrap();
        assert_eq!(lox["version"], env!("CARGO_PKG_VERSION"));
        save("unversioned.json", &report);
    }
    for name in ["report.json", "unversioned.json", "verdicts.json"] {
        let input = |state: &str| dir.join(state).join(name);
        let work = |state: &str| {
            let work = json_output(Command::new(rox).arg("work").arg(input(state)), 0);
            assert_eq!(work["format"], "rox-work-1");
            assert_eq!(work["tool"], "lox");
            if name != "verdicts.json" {
                assert_eq!(work["scope"]["format"], "lox-assessment-1");
            }
            work
        };
        let edited = work("edited");
        assert_eq!(edited["items"][0]["function"], function);
        assert_eq!(edited["items"][0]["verdict"], "refuted");
        let known = name == "report.json";
        if !known {
            let before = work("before");
            let item = &before["items"][0];
            assert_eq!(item["function"], function);
            assert_eq!(item["verdict"], "unknown");
            let why = item["why"].as_array().unwrap();
            assert!(
                why.iter()
                    .any(|w| w["message"].as_str().unwrap().contains("to be repeated")),
                "{item}"
            );
        }
        // Each example has a function verdict and exactly one rule.
        for (state, exit, lost, withheld) in [
            ("edited", 1, 2, vec!["before"]),
            ("restored", 0, 0, vec!["before", "after"]),
        ] {
            let (exit, lost, withheld) = if known {
                (exit, lost, vec![])
            } else {
                (2, 0, withheld)
            };
            let result = json_output(
                Command::new(rox)
                    .arg("compare")
                    .arg(input("before"))
                    .arg(input(state)),
                exit,
            );
            assert_eq!(result["format"], "rox-compare-1");
            assert_eq!(result["tool"], "lox");
            assert_eq!(result["passed"], exit == 0);
            assert_eq!(result["lost"], lost);
            let none = vec![];
            let found = result["withheld"].as_array().unwrap_or(&none);
            let sides = found.iter().map(|w| w["side"].as_str().unwrap());
            assert_eq!(sides.collect::<Vec<_>>(), withheld, "{result}");
            for w in found {
                assert_eq!(w["function"], function);
                assert!(w["message"].as_str().unwrap().contains("to be repeated"));
            }
            if !known {
                assert_eq!(result["gained"], 0);
            }
        }
    }
}

#[test]
#[ignore = "requires FTLC and AnTT"]
fn two_kernels_and_native_round_trip() {
    let checkout = PathBuf::from(env::var_os("PLUPLU").unwrap())
        .canonicalize()
        .unwrap();
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let report = lox(
        d,
        &["build", checkout.to_str().unwrap(), "--out", "checked"],
        0,
    );
    // Require a one-to-one match between the public exports selected by
    // the inventory, translated functions and actual kernel claims.
    let inventory = lox(d, &["coverage", checkout.to_str().unwrap()], 0);
    assert_eq!(inventory["proof"], false);
    assert_eq!(inventory["definitions"], report["coverage"]["definitions"]);
    assert_eq!(
        inventory["counts"]["word"],
        report["coverage"]["word_candidates"]
    );
    let mut modeled = std::collections::BTreeSet::new();
    for row in inventory["rows"].as_array().unwrap() {
        if let Some(export) = row["profile_export"].as_str() {
            assert_eq!(row["model"], "word", "{row}");
            assert!(modeled.insert(export), "duplicate inventory entry {export}");
        }
    }
    let functions = report["functions"].as_array().unwrap();
    assert_eq!(modeled.len(), 43);
    assert_eq!(functions.len(), modeled.len());
    assert_eq!(
        functions
            .iter()
            .map(|f| f["name"].as_str().unwrap())
            .collect::<std::collections::BTreeSet<_>>(),
        modeled
    );
    assert_eq!(
        report["claims"],
        serde_json::json!(
            functions
                .iter()
                .map(|f| format!("lox.checked_{}", f["name"].as_str().unwrap()))
                .collect::<Vec<_>>()
        )
    );
    assert_eq!(
        report["coverage"]["units"],
        report["units"].as_array().unwrap().len()
    );
    assert!(report["coverage"]["definitions"].as_u64().unwrap() > 1000);
    assert_eq!(report["kernels"], serde_json::json!(["new", "proved"]));
    // The proof adapter never changes the units passed to the native linker.
    for unit in report["units"].as_array().unwrap() {
        let source = Path::new(unit["source"].as_str().unwrap());
        let plain = d.join("direct.o");
        assert!(
            ftlc()
                .args(["-std=c++23", "-O3", "-c"])
                .arg(source)
                .arg("-o")
                .arg(&plain)
                .status()
                .unwrap()
                .success()
        );
        assert_eq!(
            fs::read(plain).unwrap(),
            fs::read(d.join("checked").join(unit["object"].as_str().unwrap())).unwrap()
        );
    }
    // Compile both a handwritten specification and Lox's own model.
    lox(
        d,
        &[
            "build",
            "checked/src/Spec.antt",
            "--proof",
            "checked/src/Proof.antt",
            "--out",
            "native",
        ],
        0,
    );
    lox(d, &["build", "checked/src/Code.antt", "--out", "again"], 0);
    fs::write(d.join("test.cpp"), include_str!("native.cpp")).unwrap();
    for output in ["native", "again"] {
        assert!(
            ftlc()
                .current_dir(d)
                .args(["-std=c++23", "-O3", "-I", output, "test.cpp"])
                .arg(format!("{output}/generated.o"))
                .args(["-o", "client"])
                .status()
                .unwrap()
                .success()
        );
        assert!(Command::new(d.join("client")).status().unwrap().success());
    }
    let verify = ["verify", "checked/src/Code.antt", "again"];
    lox(d, &verify, 0);
    fs::write(d.join("again/generated.o"), b"changed").unwrap();
    let failure = lox(d, &verify, 2);
    assert!(failure["error"].as_str().unwrap().contains("saved files"));
}

/// A member of a class template has no code of its own. Pick an instance.
fn concrete(id: &mut Value) {
    let name = id.as_str().unwrap();
    *id = json!(name.replacen("Vec::", "Vec<unsigned>::", 1));
}

/// The proofs are about models. Run PluPlu's own functions beside them.
#[test]
#[ignore = "requires PluPlu, native FTLC, Clang and both AnTT kernels"]
fn pluplu_helpers_match_their_compiled_code() {
    let checkout = PathBuf::from(env::var_os("PLUPLU").unwrap())
        .canonicalize()
        .unwrap();
    let tmp = tempfile::tempdir().unwrap();
    let out = tmp.path().join("checked");
    let build = ["build", checkout.to_str().unwrap(), "--out", "checked"];
    let report = lox(tmp.path(), &build, 0);
    let text = fs::read_to_string(out.join("definitions.json")).unwrap();
    let definitions: Vec<Value> = serde_json::from_str(&text).unwrap();
    let functions = report["functions"].as_array().unwrap();
    let mut compared = 0;
    for unit in report["units"].as_array().unwrap() {
        let source = Path::new(unit["source"].as_str().unwrap());
        let file = json!(source.file_name().unwrap().to_str().unwrap());
        let mut rows = vec![];
        for binding in unit["bindings"].as_array().unwrap() {
            let mut found = definitions.iter().filter(|d| {
                d["name"] == binding["symbol"] && d["instances"].as_array().unwrap().contains(&file)
            });
            let d = found.next().unwrap();
            assert!(found.next().is_none(), "{} is ambiguous", d["name"]);
            let place = format!("{}:{}", d["file"].as_str().unwrap(), d["line"]);
            let mut found = functions.iter().filter(|f| f["location"] == place.as_str());
            let export = &found.next().unwrap()["name"];
            assert!(found.next().is_none(), "two exports of {place}");
            let mut row = json!({
                "id": d["name"], "line": d["line"], "signature": d["signature"],
                "verdict": "proved", "project": ".", "export": export,
                "rule": {"contract": {"types": binding["inputs"], "rules": ["model"], "spec": ""}}
            });
            concrete(&mut row["id"]);
            rows.push(row);
        }
        if !rows.is_empty() {
            // The parallel loops in this unit use variables of others.
            let others = if file == "check.cpp" {
                ["base.cpp", "reader.cpp", "ref_dbg.cpp"]
                    .map(|s| source.with_file_name(s).display().to_string())
                    .to_vec()
            } else {
                vec![]
            };
            compiled::compare_with(&others, source, &rows, &out)
                .unwrap_or_else(|e| panic!("{}: {e}", source.display()));
            compared += rows.len();
        }
    }
    assert_eq!(compared, functions.len());
    assert_eq!(compared, 43);
}

#[test]
#[ignore = "requires FTLC and AnTT"]
fn mutations_fail_closed() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    fs::write(d.join("edit.antt"), include_str!("../pluplu/Spec.antt")).unwrap();
    fs::write(d.join("Proof.antt"), include_str!("../pluplu/Proof.antt")).unwrap();
    let spec = lox(d, &["model", "edit.antt", "--out", "model"], 0);
    assert_eq!(spec["claims"], serde_json::json!([]));
    assert!(!d.join("model/generated.o").exists());
    let original = fs::read_to_string(d.join("model/generated.cpp")).unwrap();
    for (old, new, goal) in [
        ("0xfu", "0x1fu", "node_tag"),
        (">> 8", ">> 7", "node_lbr"),
        ("<< 32", "<< 31", "under"),
    ] {
        let altered = original.replacen(old, new, 1);
        assert_ne!(original, altered);
        fs::write(d.join("edit.cpp"), altered).unwrap();
        let failure = lox(
            d,
            &[
                "build",
                "edit.cpp",
                "--proof",
                "Proof.antt",
                "--out",
                "wrong",
            ],
            1,
        );
        assert!(
            failure["error"].as_str().unwrap().contains(goal),
            "{failure}"
        );
        assert!(!d.join("wrong").exists());
    }
    fs::write(d.join("edit.cpp"), original).unwrap();
    for declaration in ["bad : Bit\nbad = ?", "axiom bad : Bit"] {
        fs::write(
            d.join("bad.antt"),
            format!("from lox.Word use Bit\n{declaration}\n"),
        )
        .unwrap();
        lox(
            d,
            &[
                "check", "edit.cpp", "--only", "node_tag", "--proof", "bad.antt",
            ],
            1,
        );
    }
}

#[test]
#[ignore = "requires FTLC"]
fn unsupported_and_ambiguous_code() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    for text in [
        "int f(int x) { return x+1; }",
        "unsigned f(unsigned x) { return x >> x; }",
        "unsigned f(unsigned x) { return x << 32; }",
        "unsigned f(unsigned &x) { ++x; return x; }",
        "unsigned f(unsigned *x) { return *x; }",
        "unsigned f(unsigned a){return a;} bool f(bool b){return b;}",
        "unsigned f(unsigned x){return x / 0;}",
    ] {
        fs::write(d.join("unsupported.cpp"), text).unwrap();
        lox(d, &["model", "unsupported.cpp", "--only", "f"], 2);
    }
    lox(d, &["check", "unsupported.cpp", "--only", "f"], 2);
    fs::write(d.join("unsupported.antt"), "axiom skip : Bit\n").unwrap();
    lox(d, &["build", "unsupported.antt", "--out", "no"], 2);
    assert!(!d.join("no").exists());
}

#[test]
#[ignore = "requires PluPlu, FTLC and both kernels"]
fn real_row_addressing_recovers_offsets_and_detects_the_first_wrapping_index() {
    let header = PathBuf::from(env::var_os("PLUPLU").unwrap())
        .join("src/store.h")
        .canonicalize()
        .unwrap();
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    // Exercise both functions from PluPlu itself. Only the client and its
    // contracts are generated in the private test directory.
    let source = format!("#include \"{}\"\n", header.display())
        + r#"
//@ returns x
u32 offset(u32 x) { return row_at(row_number(x)) + x % 3u; }
//@ requires i <= 1431655765u
//@ returns i
u32 inverse(u32 i) { return row_number(row_at(i)); }
int main() {
    if (offset(0xffffffffu) != 0xffffffffu) return 1;
    if (inverse(1431655765u) != 1431655765u) return 2;
    return inverse(1431655766u) == 0u ? 0 : 3;
}
"#;
    let client = dir.join("address.cpp");
    fs::write(&client, &source).unwrap();
    let report = lox(
        dir,
        &[
            "assess",
            "address.cpp",
            "--only",
            "offset",
            "--only",
            "inverse",
            "--out",
            "good",
        ],
        0,
    );
    assert!(report["inputs"][header.to_str().unwrap()].is_string());
    let rows = report["functions"].as_array().unwrap();
    assert_eq!(rows.len(), 2);
    for row in rows {
        assert_eq!(row["verdict"], "proved");
        assert!(row["decisions"]["steps"].as_u64().unwrap() > 0);
        assert_eq!(
            row["evidence"]["kernels"],
            serde_json::json!(["new", "proved"])
        );
    }
    let native = dir.join("address");
    let status = ftlc()
        .args(["-std=c++23", "-O3"])
        .arg(&client)
        .arg("-o")
        .arg(&native)
        .status()
        .unwrap();
    assert!(status.success());
    assert!(Command::new(native).status().unwrap().success());
    compiled::compare(&client, rows, &dir.join("good")).unwrap();

    fs::write(client, source.replacen("1431655765u", "1431655766u", 1)).unwrap();
    let bad = lox(
        dir,
        &["assess", "address.cpp", "--only", "inverse", "--out", "bad"],
        1,
    );
    let row = &bad["functions"][0];
    assert_eq!(row["verdict"], "refuted");
    assert_eq!(row["example"]["inputs"], serde_json::json!([1431655766]));
    assert_eq!(row["example"]["result"], 0);
    assert_eq!(
        row["witness_evidence"]["kernels"],
        serde_json::json!(["new", "proved"])
    );
}

#[test]
#[ignore = "requires PluPlu, FTLC and both kernels"]
fn actual_reader_and_fast_kernel_preconditions() {
    let src = PathBuf::from(env::var_os("PLUPLU").unwrap())
        .join("src")
        .canonicalize()
        .unwrap();
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let path = |file: &str| src.join(file).to_str().unwrap().to_owned();
    let skip = lox(
        dir,
        &[
            "assess",
            &path("fast.h"),
            "--only",
            "FK::skipped",
            "--safety-only",
        ],
        0,
    );
    assert_eq!(skip["functions"][0]["scope"], "safety");
    let reader = lox(
        dir,
        &[
            "assess",
            &path("reader.cpp"),
            "--only",
            "Worker::hexval",
            "--only",
            "lit_mask",
            "--safety-only",
        ],
        0,
    );
    assert_eq!(reader["functions"].as_array().unwrap().len(), 2);
    for r in reader["functions"].as_array().unwrap() {
        assert_eq!(r["scope"], "safety");
        assert_eq!(
            r["evidence"]["kernels"],
            serde_json::json!(["new", "proved"])
        );
    }
    // These are unrestricted function inputs, with no claim that a real
    // caller of either helper supplies an invalid shift count.
    for (file, name, args) in [
        ("fast.h", "FK::spot", [0, 64]),
        ("prelude.h", "Prelude::op", [32, 0]),
    ] {
        let bad = lox(
            dir,
            &["assess", &path(file), "--only", name, "--safety-only"],
            1,
        );
        let r = &bad["functions"][0];
        assert_eq!(r["verdict"], "refuted");
        assert_eq!(r["example"]["inputs"], serde_json::json!(args));
        assert!(
            r["example"]["violated"]
                .as_str()
                .unwrap()
                .contains("shift count")
        );
        assert_eq!(
            r["witness_evidence"]["kernels"],
            serde_json::json!(["new", "proved"])
        );
    }
    let source = format!("#include \"{}\"\n", path("fast.h"))
        + r#"
//@ requires drop < 64u
//@ safe
u64 locate(u64 key, u32 drop) { return FK::spot(key, drop); }
//@ requires o < 32u
//@ returns (p.native & (1u << o)) != 0u
bool enabled(const Prelude &p, u32 o) { return p.op(o); }
"#;
    let client = dir.join("guarded.cpp");
    fs::write(&client, source).unwrap();
    let guarded = lox(dir, &["assess", "guarded.cpp", "--out", "guarded"], 0);
    assert_eq!(guarded["functions"][1]["scope"], "result_and_safety");
    let rows = guarded["functions"].as_array().unwrap();
    compiled::compare(&client, rows, &dir.join("guarded")).unwrap();

    // The implementation dispatches on three ASCII ranges. The independent
    // result rule folds case and handles the decimal digits separately.
    let digits = format!("#include \"{}\"\n", path("reader.cpp"))
        + r#"
//@ returns (c >= 48 && c <= 57) ? c - 48 : ((c | 32) >= 97 && (c | 32) <= 102) ? (c | 32) - 87 : -1
int digit(unsigned char c) { return Worker::hexval(c); }
"#;
    let client = dir.join("digits.cpp");
    fs::write(&client, &digits).unwrap();
    let ok = lox(dir, &["assess", "digits.cpp", "--out", "digits"], 0);
    assert_eq!(
        ok["functions"][0]["rule"]["contract"]["inputs"],
        serde_json::json!([8])
    );
    let rows = ok["functions"].as_array().unwrap();
    compiled::compare(&client, rows, &dir.join("digits")).unwrap();
    fs::write(dir.join("digits.cpp"), digits.replace("- 87", "- 86")).unwrap();
    let off = lox(dir, &["assess", "digits.cpp"], 1);
    let r = &off["functions"][0];
    assert_eq!(r["verdict"], "refuted");
    let c = r["example"]["inputs"][0].as_u64().unwrap();
    assert!((65..=70).contains(&c) || (97..=102).contains(&c));
    assert_eq!(r["example"]["result"], (c | 32) - 87);
}

#[test]
#[ignore = "requires PluPlu, native FTLC and both AnTT kernels"]
fn real_budget_transitions_and_vector_clear() {
    let src = PathBuf::from(env::var_os("PLUPLU").unwrap()).join("src");
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    // Match a declaration once. The body and all constants come from
    // the checkout. Contracts are inserted only in these scratch files.
    let annotate = |source: String, decl: &str, clauses: &str| {
        assert_eq!(source.matches(decl).count(), 1, "{decl}");
        source.replace(decl, &format!("{clauses}\n{decl}"))
    };
    let base = annotate(
        fs::read_to_string(src.join("base.h")).unwrap(),
        "  void clear() { n = 0; }",
        "  //@ ensures this->n == 0u",
    );
    let probe = annotate(
        fs::read_to_string(src.join("probe.h")).unwrap(),
        "  void begin(u64 steps)",
        r#"  //@ ensures this->steps0 == steps && this->limit == this->START
  //@ ensures this->inside == 0 && this->lost == 0"#,
    );
    let probe = annotate(
        probe,
        "  void ended(u64 spent)",
        r#"  //@ ensures this->inside == old(this->inside) + spent
  //@ ensures this->limit == (old(this->limit) > this->START ? old(this->limit) >> 1u : old(this->limit))"#,
    );
    let probe = annotate(
        probe,
        "  void ran_out(u64 spent)",
        r#"  //@ ensures this->inside == old(this->inside) + spent
  //@ ensures this->lost == old(this->lost) + spent
  //@ ensures this->limit == (old(this->limit) < 16777216ull ? old(this->limit) + old(this->limit) : old(this->limit))"#,
    );
    fs::write(dir.join("base.h"), base).unwrap();
    fs::write(dir.join("probe.h"), &probe).unwrap();
    fs::write(dir.join("case.cpp"), include_str!("cpp/probe.cpp")).unwrap();
    assert!(
        ftlc()
            .current_dir(dir)
            .args(["-std=c++23", "-O3", "case.cpp", "-o", "probe"])
            .status()
            .unwrap()
            .success()
    );
    assert!(Command::new(dir.join("probe")).status().unwrap().success());

    for (file, names) in [
        ("base.h", &["Vec::clear"][..]),
        (
            "probe.h",
            &[
                "ProbeBudget::begin",
                "ProbeBudget::ended",
                "ProbeBudget::ran_out",
            ][..],
        ),
    ] {
        let out = file.replace('.', "-");
        let mut opts = vec!["assess", file, "--out", &out];
        for name in names {
            opts.extend(["--only", name]);
        }
        let good = lox(dir, &opts, 0);
        let mut rows = good["functions"].as_array().unwrap().clone();
        assert_eq!(rows.len(), names.len());
        for name in names {
            let row = rows.iter().find(|r| r["id"] == *name).unwrap();
            assert_eq!(row["scope"], "state_and_safety");
            assert_eq!(row["verdict"], "proved");
            assert_eq!(
                row["evidence"]["kernels"],
                serde_json::json!(["new", "proved"])
            );
        }
        for row in &mut rows {
            concrete(&mut row["id"]);
        }
        compiled::compare(&dir.join("case.cpp"), &rows, &dir.join(&out)).unwrap();
    }
    let bad = probe.replace("limit < MOST", "limit <= MOST");
    assert_ne!(probe, bad);
    fs::write(dir.join("probe.h"), bad).unwrap();
    let bad = lox(
        dir,
        &["assess", "probe.h", "--only", "ProbeBudget::ran_out"],
        1,
    );
    let row = &bad["functions"][0];
    assert_eq!(row["verdict"], "refuted");
    let limit = row["rule"]["contract"]["parameters"]
        .as_array()
        .unwrap()
        .iter()
        .position(|p| p == "this->limit")
        .unwrap();
    assert_eq!(row["example"]["inputs"][limit], 1u64 << 24);
    assert_eq!(row["example"]["after"]["this->limit"], 1u64 << 25);
    assert_eq!(
        row["witness_evidence"]["kernels"],
        serde_json::json!(["new", "proved"])
    );
}

#[test]
#[ignore = "requires PluPlu, native FTLC and both AnTT kernels"]
fn reader_links_round_trip_with_a_six_bit_mark() {
    let src = PathBuf::from(env::var_os("PLUPLU").unwrap())
        .join("src")
        .canonicalize()
        .unwrap();
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let reader = src.join("reader.cpp");
    let client = include_str!("cpp/links.cpp");
    let source = format!("#include \"{}\"\n{client}", reader.display());
    fs::write(dir.join("links.cpp"), &source).unwrap();
    let good = lox(
        dir,
        &[
            "assess",
            "links.cpp",
            "--out",
            "proof",
            "--only",
            "round_id",
            "--only",
            "round_mark",
            "--only",
            "within_range",
        ],
        0,
    );
    let rows = good["functions"].as_array().unwrap();
    assert_eq!(rows.len(), 3);
    for r in rows {
        assert_eq!(r["verdict"], "proved");
        assert_eq!(
            r["evidence"]["kernels"],
            serde_json::json!(["new", "proved"])
        );
    }
    let id = rows.iter().find(|r| r["id"] == "round_id").unwrap();
    let proof = dir
        .join("proof")
        .join(id["project"].as_str().unwrap())
        .join("src/Proof.antt");
    let text = fs::read_to_string(proof).unwrap();
    assert_eq!(text.matches("= forceLow ").count(), 26);
    // Link only the six declarations used in this independent executable.
    // The universal proof above uses the complete original translation unit.
    let live = fs::read_to_string(reader).unwrap();
    let mut native = String::from("#include \"base.h\"\n");
    for prefix in [
        "const u32 MARK_BITS =",
        "const u32 MIDDLE =",
        "FORCE_INLINE u32 make_link(",
        "FORCE_INLINE bool in_reach(",
        "FORCE_INLINE u32 linked_row(",
        "FORCE_INLINE bool same_mark(",
    ] {
        let mut matches = live.lines().filter(|s| s.starts_with(prefix));
        native.push_str(matches.next().unwrap());
        assert!(matches.next().is_none());
        native.push('\n');
    }
    native.push_str(client);
    fs::write(dir.join("native.cpp"), native).unwrap();
    assert!(
        ftlc()
            .current_dir(dir)
            .args(["-std=c++23", "-O3", "-I"])
            .arg(&src)
            .args(["native.cpp", "-o", "check"])
            .status()
            .unwrap()
            .success()
    );
    assert!(Command::new(dir.join("check")).status().unwrap().success());
    let headers = [format!("-I{}", src.display())];
    compiled::compare_with(&headers, &dir.join("links.cpp"), rows, &dir.join("proof")).unwrap();
    fs::write(
        dir.join("links.cpp"),
        source.replacen("mark < 64u", "mark <= 64u", 1),
    )
    .unwrap();
    let bad = lox(dir, &["assess", "links.cpp", "--only", "round_id"], 1);
    let row = &bad["functions"][0];
    assert_eq!(row["example"]["inputs"], serde_json::json!([0, 0, 64]));
    assert_eq!(row["example"]["result"], 1);
    assert_eq!(row["example"]["expected"], 0);
    assert_eq!(
        row["witness_evidence"]["kernels"],
        serde_json::json!(["new", "proved"])
    );
}

#[test]
#[ignore = "requires Rox, FTLC and both AnTT kernels"]
fn rox_accepts_receiver_and_safety_only_assessments_in_both_formats() {
    for (name, scope, source, old, new) in [
        (
            "Counter::advance",
            "state_and_safety",
            r#"struct Counter {
    unsigned n;
    //@ ensures this->n == old(this->n) + 1u
    void advance() { ++n; }
};"#,
            "++n",
            "--n",
        ),
        (
            "shift",
            "safety",
            r#"//@ requires k < 32u
//@ safe
void shift(unsigned k) { unsigned value = 1u << k; }
"#,
            "<< k",
            "<< (k+1u)",
        ),
    ] {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        let check = |s: &str, state: &str, code| {
            fs::write(dir.join("case.cpp"), s).unwrap();
            let full = lox(
                dir,
                &["assess", "case.cpp", "--only", name, "--out", state],
                code,
            );
            let row = &full["functions"][0];
            assert_eq!(row["scope"], scope);
            assert_eq!(row["asked"].as_array().unwrap().len(), 1);
            assert_eq!(row["id"], name);
            assert_eq!(row["verdict"], full["verdicts"]["functions"][0]["verdict"]);
            if code == 0 {
                assert_eq!(row["verdict"], "proved");
                assert_eq!(
                    row["evidence"]["kernels"],
                    serde_json::json!(["new", "proved"])
                );
            } else {
                assert_eq!(row["verdict"], "refuted");
                assert_eq!(
                    row["witness_evidence"]["kernels"],
                    serde_json::json!(["new", "proved"])
                );
                if scope == "state_and_safety" {
                    assert!(row["example"]["after"]["this->n"].is_u64());
                } else {
                    assert_eq!(row["example"]["inputs"], serde_json::json!([31]));
                }
            }
            full
        };
        let before = check(source, "before", 0);
        let edited = check(&source.replace(old, new), "edited", 1);
        let restored = check(source, "restored", 0);
        assert_eq!(
            before["functions"][0]["rule"]["digest"],
            edited["functions"][0]["rule"]["digest"]
        );
        assert_ne!(before["source"], edited["source"]);
        assert_eq!(before["verdicts"], restored["verdicts"]);
        if let Some(rox) = env::var_os("LOX_TEST_ROX") {
            check_rox_reports(dir, Path::new(&rox), name);
        }
    }
}

#[test]
#[ignore = "requires PluPlu, native FTLC and both AnTT kernels"]
fn order_maximum_reduces_initializer_lists_and_checks_the_live_prefix() {
    let order = PathBuf::from(env::var_os("PLUPLU").unwrap())
        .join("src/order.cpp")
        .canonicalize()
        .unwrap();
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let client = include_str!("cpp/maximum.cpp");
    let source = format!("#include \"{}\"\n{client}", order.display());
    fs::write(dir.join("calls.cpp"), &source).unwrap();

    let names = ["max_zero", "max_one", "max_two", "max_three", "max_seven"];
    let mut args = vec!["assess", "calls.cpp", "--out", "calls"];
    for name in names {
        args.extend(["--only", name]);
    }
    let report = lox(dir, &args, 0);
    let rows = report["functions"].as_array().unwrap();
    assert_eq!(rows.len(), names.len());
    for name in names {
        let row = rows.iter().find(|r| r["id"] == name).unwrap();
        assert_eq!(row["verdict"], "proved");
        assert_eq!(
            row["evidence"]["kernels"],
            serde_json::json!(["new", "proved"])
        );
    }
    compiled::compare(&dir.join("calls.cpp"), rows, &dir.join("calls")).unwrap();

    // Replace the last input in the *caller*. A distinguishing assignment
    // must put c strictly above both a and b, even when they are equal.
    let broken = source.replace("max_of({a, b, c})", "max_of({a, b, a})");
    assert_ne!(broken, source);
    fs::write(dir.join("calls.cpp"), broken).unwrap();
    let bad = lox(dir, &["assess", "calls.cpp", "--only", "max_three"], 1);
    let row = &bad["functions"][0];
    assert_eq!(row["verdict"], "refuted");
    let values = row["example"]["inputs"].as_array().unwrap();
    let [a, b, c] = values.as_slice() else {
        panic!("wrong input arity")
    };
    let max_ab = a.as_u64().unwrap().max(b.as_u64().unwrap());
    assert!(c.as_u64().unwrap() > max_ab);
    assert_eq!(row["example"]["result"], max_ab);
    assert_eq!(&row["example"]["expected"], c);
    assert_eq!(
        row["witness_evidence"]["kernels"],
        serde_json::json!(["new", "proved"])
    );

    // Isolate only the live definition to avoid linking the full application.
    let live = fs::read_to_string(order).unwrap();
    let start = live.find("static u32 max_of(").unwrap();
    let end = start + live[start..].find("\n}").unwrap() + 2;
    let body = &live[start..end];
    let native = format!(
        "#include <initializer_list>\nusing u32 = unsigned;\n//@ requires xs.size() <= 8u\n//@ safe\n{body}\n{client}"
    );
    fs::write(dir.join("native.cpp"), &native).unwrap();
    assert!(
        ftlc()
            .current_dir(dir)
            .args(["-std=c++23", "-O3", "native.cpp", "-o", "check"])
            .status()
            .unwrap()
            .success()
    );
    assert!(Command::new(dir.join("check")).status().unwrap().success());

    let safety = ["assess", "native.cpp", "--only", "max_of"];
    let proved = lox(dir, &safety, 0);
    let r = &proved["functions"][0];
    assert_eq!(r["scope"], "safety");
    assert_eq!(r["verdict"], "proved");
    assert_eq!(
        r["evidence"]["kernels"],
        serde_json::json!(["new", "proved"])
    );
    fs::write(dir.join("native.cpp"), native.replace("<= 8u", "<= 9u")).unwrap();
    let limit = lox(dir, &safety, 1);
    let r = &limit["functions"][0];
    assert_eq!(r["verdict"], "open");
    assert_eq!(r["bound_example"]["inputs"][0], 9);
    assert_eq!(
        r["witness_evidence"]["kernels"],
        serde_json::json!(["new", "proved"])
    );
}
