//! Run with make lux-prove for the core and contracts, make lux-rattle
//! to include the toolchain compatibility probes.
//! Each probe is an independent, dependency-free rat package. The compiler
//! host is never passed off as part of the proved subset.
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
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
        include_str!("../proofs/Lib.antt"),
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
    } else if log.contains("has goals that its tactic doesn't prove")
        // Rat retains only the tail of a long counterexample. The named
        // obligation and the tactic's diagnosis survive the lost header.
        || (log.contains("the goal does not follow.")
            && log.contains("from Rattle.lux_probe.crate.needs use "))
    {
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
        .map(|line| {
            let Some(rule) = line.strip_prefix("//% ") else {
                return line;
            };
            assert!(
                rule == "#[total]" || rule.starts_with("ensures ") || rule.starts_with("requires ")
            );
            rule
        })
        .collect::<Vec<_>>()
        .join("\n");
    format!("#![dialect(Rust)]\n{annotated}\n")
}

#[test]
#[ignore = "requires rat and the pinned Rattle toolchain"]
fn control_flow_contracts() {
    let source = contracts(include_str!("../src/flow.rs"));
    let positive = prove("control flow", &source, &[], None);
    assert_eq!(positive["result"], "accepted", "{}", positive["log"]);
    let wrong = source.replace("next: a.next && b.next", "next: a.next || b.next");
    assert_ne!(wrong, source);
    let negative = prove("skipped return", &wrong, &[], None);
    assert_eq!(negative["result"], "unproved", "{}", negative["log"]);
    assert!(
        negative["log"]
            .as_str()
            .unwrap()
            .contains("sequence-returns-clause-next_path-goal")
    );
}

// Compare the complete list of free functions and their one-line Rox
// rules with the source. A successful process alone can omit a rule.
fn check_rox(file: &str, source: &str, report: &Value) -> Result<()> {
    let proof = &report["verification"];
    let digest = format!("{:x}", Sha256::digest(source));
    ensure!(
        report["format"] == "rox-check-1" && report["sources"] == json!({(file): digest}),
        "wrong report or source"
    );
    ensure!(
        report["aside"] == json!([]) && report["refused"] == json!([]),
        "omitted or refused code"
    );
    ensure!(
        proof["rattle"] == PIN
            && proof["prover_sha256"]
                == "61271a2f4dd96f98f664ed7c5f99656b859fc3d1ad75fe636ee6a3796291854f"
            && proof["ends"] == true
            && proof["fresh"] == true
            && proof["selected_file"] == file
            && report["target"] == "x86_64-unknown-linux-gnu",
        "unexpected prover or scope"
    );
    let mut rows = report["functions"]
        .as_array()
        .context("no functions")?
        .iter();
    let mut rules = Vec::new();
    let mut functions = 0;
    for (i, line) in source.lines().enumerate() {
        if let Some(rule) = line.strip_prefix("//@ ") {
            ensure!(
                rule.starts_with("ensures "),
                "unexpected rule at line {}",
                i + 1
            );
            rules.push(json!({"line":i+1,"text":rule,"proved":"yes"}));
        }
        if let Some(signature) = line.strip_prefix("pub fn ") {
            let name = signature
                .split_once('(')
                .context("missing function name")?
                .0;
            let row = rows.next().context("missing function")?;
            ensure!(
                row["file"] == file && row["name"] == name && row["line"] == i + 1,
                "wrong location for {name}"
            );
            ensure!(
                row["safe"] == "yes" && row["panics"] == "never" && row["ends"] == "yes",
                "incomplete result for {name}"
            );
            ensure!(
                !rules.is_empty() && row["rules"] == json!(rules),
                "missing or unproved rule for {name}"
            );
            rules.clear();
            functions += 1;
        }
    }
    ensure!(
        functions > 0 && rows.next().is_none() && rules.is_empty(),
        "inconsistent function list"
    );
    Ok(())
}

#[test]
#[ignore = "requires Rox and the pinned Rattle toolchain"]
fn rox_totals() -> Result<()> {
    let rox = std::env::var_os("ROX").unwrap_or_else(|| "rox".into());
    for file in ["layout.rs", "flow.rs"] {
        // Isolate the exact module from the CLI's Cargo dependencies.
        let tmp = tempfile::tempdir()?;
        let original = Path::new("src").join(file);
        let source = fs::read_to_string(&original)?;
        let input = tmp.path().join(file);
        fs::write(&input, &source)?;
        let output = Command::new(&rox)
            .args(["check", "--ends", "--fresh", "--json"])
            .arg(&input)
            .output()
            .context("starting Rox, set ROX or put rox on PATH")?;
        ensure!(
            output.status.success(),
            "{file}: {}{}",
            String::from_utf8_lossy(&output.stderr),
            String::from_utf8_lossy(&output.stdout)
        );
        ensure!(
            fs::read_to_string(original)? == source && fs::read_to_string(input)? == source,
            "source changed during proof"
        );
        let mut report: Value = serde_json::from_slice(&output.stdout)?;
        check_rox(file, &source, &report)?;
        fs::create_dir_all("target")?;
        fs::write(format!("target/{file}.rox.json"), &output.stdout)?;
        println!(
            "{file}  {} functions, {} rules proved",
            report["functions"].as_array().unwrap().len(),
            source.matches("//@ ensures ").count()
        );
        assert!(check_rox(file, &format!("{source}\n"), &report).is_err());
        report["functions"][0]["rules"]
            .as_array_mut()
            .unwrap()
            .pop();
        assert!(check_rox(file, &source, &report).is_err());
    }
    Ok(())
}

#[test]
#[ignore = "requires rat and the pinned Rattle toolchain"]
fn layout_contracts() {
    let contracts = contracts(include_str!("../src/layout.rs"));
    let wrong = contracts.replace("if out < count", "if out <= count");
    assert_ne!(wrong, contracts);
    let positive = prove("layout contracts", &contracts, &[], None);
    assert_eq!(positive["result"], "accepted", "{}", positive["log"]);
    let negative = prove("wrong boundary", &wrong, &[], None);
    assert_eq!(negative["result"], "unproved", "{}", negative["log"]);
    assert!(negative["log"].as_str().unwrap().contains("source_bit"));
}

#[test]
#[ignore = "requires rat and the pinned Rattle toolchain"]
fn compatibility() {
    let mut rows = vec![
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
    for row in &rows[..4] {
        assert_eq!(row["result"], "accepted", "{row}");
    }
}
