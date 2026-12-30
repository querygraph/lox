//! Rat hands over a snapshot. Lox extracts the selected model and reports
//! the transitive inputs. The caller owns the cross-language theorem.
use serde_json::{Value, json};
use std::{fs, path::Path, process::Command};

fn ask(dir: &Path, request: &Value, folder: &str, ok: bool) -> Value {
    fs::write(
        dir.join("request.json"),
        serde_json::to_vec(request).unwrap(),
    )
    .unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_lox"))
        .current_dir(dir)
        .args(["claims", "request.json", "--out", folder])
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(if ok { 0 } else { 2 }),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    if !ok {
        assert!(!dir.join(folder).exists());
        return json!(String::from_utf8_lossy(&out.stderr));
    }
    let info: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(info["format"], "engine-run-1");
    assert_eq!(info["exit"], 0);
    assert!(Path::new(info["roots"]["toolchain:"].as_str().unwrap()).is_dir());
    let folder = dir.join(folder);
    let file = |name: &str| fs::read(folder.join(name)).unwrap();
    let report: Value = serde_json::from_slice(&file("report.json")).unwrap();
    let result: Value = serde_json::from_slice(&file("result.json")).unwrap();
    assert_eq!(result["format"], "engine-claims-1");
    assert_eq!(result["claims"], json!([]));
    assert_eq!(report["status"], "model");
    assert_eq!(report["units"][0]["selected"], json!(["FK::under"]));
    assert_eq!(report["input"], "bridge/under.cpp");
    assert_eq!(report["units"][0]["source"], report["input"]);
    assert_eq!(report["claims"], json!([]));
    for f in ["src/Code.antt", "src/Word.antt"] {
        use sha2::Digest;
        assert_eq!(
            report["sha256"][f],
            format!("{:x}", sha2::Sha256::digest(file(f)))
        );
    }
    let data = json!({"report":report,"result":result});
    assert!(
        !data
            .to_string()
            .contains(dir.canonicalize().unwrap().to_str().unwrap())
    );
    data
}

fn request() -> Value {
    let target = if cfg!(all(target_os = "macos", target_arch = "x86_64")) {
        "x86_64-linux".to_string()
    } else {
        format!("{}-{}", std::env::consts::ARCH, std::env::consts::OS)
    };
    json!({"format":"engine-request-1","operation":"model","engine":"lox","target":target,
       "root":".","units":[{"name":"under","source":"bridge/under.cpp","symbol":"FK::under"}],
       "supplied":[],"claims":[]})
}

const BODY: &str = "struct FK { static unsigned long long under(unsigned a, unsigned b) { return (static_cast<unsigned long long>(a) << 32) | b; } };\n";

#[test]
#[ignore = "requires FTLC"]
fn relocatable_model_binds_the_exact_source() {
    let first = tempfile::tempdir().unwrap();
    let second = tempfile::tempdir().unwrap();
    for root in [first.path(), second.path()] {
        fs::create_dir(root.join("bridge")).unwrap();
        fs::write(root.join("bridge/under.cpp"), BODY).unwrap();
    }
    let src = first.path();
    let a = ask(src, &request(), "a", true);
    let b = ask(second.path(), &request(), "b", true);
    assert_eq!(a, b);
    fs::write(
        second.path().join("bridge/under.cpp"),
        BODY.replace("<< 32", "<< 31"),
    )
    .unwrap();
    let edit = ask(second.path(), &request(), "changed", true);
    assert_ne!(
        a["report"]["sha256"]["src/Code.antt"],
        edit["report"]["sha256"]["src/Code.antt"]
    );
    assert_eq!(
        fs::read_to_string(src.join("bridge/under.cpp")).unwrap(),
        BODY
    );
    let mut other = request();
    other["target"] = json!("other");
    ask(src, &other, "wrong", false);
}

/// Whoever asks for a model applies it to every input. So there is none if
/// some inputs reach code that Lox cannot read, or undefined behavior.
#[test]
#[ignore = "requires FTLC"]
fn a_model_for_some_inputs_is_refused() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::create_dir(dir.join("bridge")).unwrap();
    let hidden = "unsigned hidden(unsigned x) { volatile unsigned y = x; return y; }\n";
    for (guard, reason) in [
        ("if (b > 7u) return hidden(b);", "volatile local"),
        ("if (b > 7u) __builtin_unreachable();", "unreachable code"),
        ("a /= b;", "divisor"),
    ] {
        let body = BODY.replace("{ return", &format!("{{ {guard} return"));
        assert_ne!(body, BODY);
        fs::write(dir.join("bridge/under.cpp"), format!("{hidden}{body}")).unwrap();
        let error = ask(dir, &request(), "refused", false);
        let error = error.as_str().unwrap();
        assert!(error.contains("requires a safety proof"), "{error}");
        assert!(error.contains(reason), "{error}");
    }
}

#[test]
#[ignore = "requires native FTLC with local includes"]
fn track_header_contents_and_search_misses() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::create_dir(dir.join("bridge")).unwrap();
    fs::write(dir.join("bridge/under.cpp"), "#include \"pack.h\"\n").unwrap();
    fs::write(dir.join("pack.h"), BODY).unwrap();
    let original = ask(dir, &request(), "original", true);
    let inputs = original["result"]["inputs"].as_array().unwrap();
    assert!(inputs.contains(&json!({"path":"bridge/pack.h","absent":true})));
    fs::write(dir.join("pack.h"), BODY.replace("<< 32", "<< 31")).unwrap();
    let changed = ask(dir, &request(), "changed", true);
    assert_ne!(original["report"]["units"], changed["report"]["units"]);
    fs::write(dir.join("bridge/pack.h"), BODY).unwrap();
    let shadow = ask(dir, &request(), "shadow", true);
    assert_ne!(changed["result"]["inputs"], shadow["result"]["inputs"]);
    assert_eq!(
        original["report"]["sha256"]["src/Code.antt"],
        shadow["report"]["sha256"]["src/Code.antt"]
    );
}

#[test]
fn reject_ambiguous_or_escaping_request_before_extraction() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    for (k, v) in [
        ("extra", json!(1)),
        ("operation", json!("prove")),
        ("root", json!("..")),
        ("claims", json!([{}])),
        ("units", json!([])),
        ("supplied", json!([{}])),
        ("engine", json!("box")),
    ] {
        let mut req = request();
        req[k] = v;
        ask(root, &req, "out", false);
    }
    for file in ["../bad.cpp", "/tmp/bad.cpp", "bad//under.cpp", "a/./f.cpp"] {
        let mut req = request();
        req["units"][0]["source"] = json!(file);
        ask(root, &req, "out", false);
    }
    #[cfg(unix)]
    {
        let outside = tempfile::tempdir().unwrap();
        fs::write(outside.path().join("under.cpp"), BODY).unwrap();
        std::os::unix::fs::symlink(outside.path(), root.join("bridge")).unwrap();
        ask(root, &request(), "out", false);
    }
}
