//! Live tests with the real compiler, elaborator and both kernels.
use serde_json::Value;
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

fn lux(dir: &Path, args: &[&str], expected: i32) -> Value {
    let p = Command::new(env!("CARGO_BIN_EXE_lux"))
        .current_dir(dir)
        .args(args)
        .arg("--json")
        .output()
        .unwrap();
    assert_eq!(
        p.status.code(),
        Some(expected),
        "{args:?}\n{}{}",
        String::from_utf8_lossy(&p.stdout),
        String::from_utf8_lossy(&p.stderr)
    );
    serde_json::from_slice(&p.stdout).unwrap()
}

fn ftlc() -> Command {
    Command::new(env::var_os("FTLC").expect("run make lux-test"))
}

#[test]
#[ignore = "requires FTLC and AnTT"]
fn two_kernels_and_native_round_trip() {
    let checkout = PathBuf::from(env::var_os("PLUPLU").unwrap())
        .canonicalize()
        .unwrap();
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let report = lux(
        d,
        &["build", checkout.to_str().unwrap(), "--out", "checked"],
        0,
    );
    assert_eq!(report["claims"].as_array().unwrap().len(), 16);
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
    // Compile both a handwritten specification and Lux's own model.
    lux(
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
    lux(d, &["build", "checked/src/Code.antt", "--out", "again"], 0);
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
    lux(d, &verify, 0);
    fs::write(d.join("again/generated.o"), b"changed").unwrap();
    let failure = lux(d, &verify, 2);
    assert!(failure["error"].as_str().unwrap().contains("saved files"));
}

#[test]
#[ignore = "requires FTLC and AnTT"]
fn mutations_fail_closed() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    fs::write(d.join("edit.antt"), include_str!("../pluplu/Spec.antt")).unwrap();
    fs::write(d.join("Proof.antt"), include_str!("../pluplu/Proof.antt")).unwrap();
    let spec = lux(d, &["model", "edit.antt", "--out", "model"], 0);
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
        let failure = lux(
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
            format!("from lux.Word use Bit\n{declaration}\n"),
        )
        .unwrap();
        lux(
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
        "int f(int x) { return x; }",
        "unsigned f(unsigned x) { return x >> x; }",
        "unsigned f(unsigned x) { return x << 32; }",
        "unsigned f(unsigned x) { ++x; return x; }",
        "unsigned f(unsigned *x) { return *x; }",
        "unsigned f(unsigned a){return a;} bool f(bool b){return b;}",
        "unsigned f(unsigned x){return x / 0;}",
    ] {
        fs::write(d.join("unsupported.cpp"), text).unwrap();
        lux(d, &["model", "unsupported.cpp", "--only", "f"], 2);
    }
    lux(d, &["check", "unsupported.cpp", "--only", "f"], 2);
    fs::write(d.join("unsupported.antt"), "axiom skip : Bit\n").unwrap();
    lux(d, &["build", "unsupported.antt", "--out", "no"], 2);
    assert!(!d.join("no").exists());
}
