//! Run with cargo test --test rattle -- --ignored --nocapture.
//! Each probe is an independent, dependency-free rat package. The compiler
//! host is never passed off as part of the proved subset.
use serde_json::{Value, json};
use std::{fs, path::Path, process::Command};

const PIN: &str = "3237c1496bb7566637d2bacf51c67d8c984d4e56";

fn prove(label: &str, root: &str, files: &[&str], feature: Option<&str>) -> Value {
    let tmp = tempfile::tempdir().unwrap();
    let path = tmp.path();
    fs::create_dir(path.join("src")).unwrap();
    fs::create_dir(path.join("proofs")).unwrap();
    fs::write(
        path.join("rat.toml"),
        "[package]\nname = \"lux_probe\"\nversion = \"0.1.0\"\n[dependencies]\n",
    )
    .unwrap();
    fs::write(
        path.join("proofs/Lib.antt"),
        "pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic\n",
    )
    .unwrap();
    fs::write(path.join("src/lib.rt"), root).unwrap();
    for f in files {
        fs::copy(Path::new("src").join(f), path.join("src").join(f)).unwrap();
    }
    if let Some(src) = feature {
        fs::write(path.join("src/feature.rs"), src).unwrap();
        let native = Command::new("rustc")
            .current_dir(path)
            .args(["--edition=2024", "--crate-type=lib", "src/feature.rs"])
            .status()
            .unwrap();
        assert!(native.success(), "{label} is not valid native Rust");
    }
    let result = Command::new("rat")
        .args(["--offline", "prove", "--json"])
        .current_dir(path)
        .output()
        .expect("rat must be available");
    let out = String::from_utf8_lossy(&result.stdout);
    let data = serde_json::Deserializer::from_str(&out)
        .into_iter::<Value>()
        .next()
        .and_then(Result::ok)
        .unwrap_or_else(|| {
            panic!(
                "no rat result for {label}: {out} {}",
                String::from_utf8_lossy(&result.stderr)
            )
        });
    assert_eq!(
        data["rattle"], PIN,
        "review the Rattle revision before changing the baseline"
    );
    let p = &data["packages"][0];
    assert_eq!(p["name"], "lux_probe");
    let accepted = p["proved"].as_bool().unwrap();
    assert_eq!(accepted, result.status.success());
    let log = p["log"].as_str().unwrap();
    let verdict = if accepted {
        "accepted"
    } else if log.contains("has goals that its tactic doesn't prove") {
        "unproved"
    } else if log.contains("error:") && log.contains("src/") {
        "rejected"
    } else {
        panic!("{label}: {log}")
    };
    println!(
        "{label:24} {verdict:12} {}",
        log.lines().next().unwrap_or("")
    );
    json!({"name":label,"result":verdict,"log":log,"files":files,"feature":feature})
}

fn contracts(src: &str) -> String {
    let annotated = src
        .lines()
        .map(|l| l.strip_prefix("//% ").unwrap_or(l))
        .collect::<Vec<_>>()
        .join("\n");
    format!("#![dialect(Rust)]\n{annotated}\n")
}

#[test]
#[ignore = "requires rat and the pinned Rattle toolchain"]
fn control_flow() {
    let source = contracts(include_str!("../src/flow.rs"));
    let positive = prove("control flow", &source, &[], None);
    assert_eq!(positive["result"], "accepted", "{}", positive["log"]);
    let wrong = source.replace("a.next && b.next", "a.next || b.next");
    assert_ne!(wrong, source);
    let negative = prove("skipped return", &wrong, &[], None);
    assert_eq!(negative["result"], "unproved", "{}", negative["log"]);
    assert!(negative["log"].as_str().unwrap().contains("sequence"));
}

#[test]
#[ignore = "requires rat and the pinned Rattle toolchain"]
fn compatibility() {
    let contracts = contracts(include_str!("../src/layout.rs"));
    let wrong = contracts.replace("if out < count", "if out <= count");
    assert_ne!(wrong, contracts);
    let mut rows = vec![
        prove("layout contracts", &contracts, &[], None),
        prove("wrong boundary", &wrong, &[], None),
        prove(
            "expression lowering",
            "pub mod ir;\npub mod layout;\npub mod ops;\n",
            &["ir.rs", "layout.rs", "ops.rs"],
            None,
        ),
        prove(
            "AnTT generator",
            "pub mod ir;\npub mod layout;\npub mod word;\n",
            &["ir.rs", "layout.rs", "word.rs", "Word.antt"],
            None,
        ),
        prove(
            "C++ generator",
            "pub mod ir;\npub mod layout;\npub mod reverse;\n",
            &["ir.rs", "layout.rs", "reverse.rs"],
            None,
        ),
    ];
    for (name, src) in [
        (
            "maps and sets",
            "use std::collections::{BTreeSet,BTreeMap}; pub fn keys(m:BTreeMap<String,u8>)->BTreeSet<String>{m.into_keys().collect()}",
        ),
        (
            "filesystem",
            "pub fn source(path:&str)->bool{std::fs::read_to_string(path).is_ok()}",
        ),
        (
            "process launch",
            "pub fn child()->bool{std::process::Command::new(\"ftlc\").arg(\"--version\").status().is_ok()}",
        ),
        (
            "timeout clock",
            "pub fn clock()->u128{std::time::Instant::now().elapsed().as_millis()}",
        ),
    ] {
        rows.push(prove(name, "pub mod feature;\n", &[], Some(src)));
    }
    rows.push(prove("I/O explicitly allowed",
        "#![dialect(Rust)]\n#[unconfined]\npub fn host(path:&str)->bool { let _start=std::time::Instant::now(); std::fs::read_to_string(path).is_ok() }\n", &[],None));
    let report = json!({"rattle":PIN,"probes":rows});
    fs::create_dir_all("target").unwrap();
    fs::write(
        "target/rattle.json",
        serde_json::to_vec_pretty(&report).unwrap(),
    )
    .unwrap();
    assert_eq!(rows[0]["result"], "accepted");
    assert_eq!(rows[1]["result"], "unproved");
    assert!(rows[1]["log"].as_str().unwrap().contains("source_bit"));
    for row in &rows[2..6] {
        assert_eq!(row["result"], "accepted", "{row}");
    }
}
