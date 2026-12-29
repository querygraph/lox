//! Rat treats Git dependencies as unproved. Stage the exact Cargo revision
//! as a path dependency, independently of local work in ../rats.
use anyhow::{Context, Result, ensure};
use serde_json::Value;
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    process::Command,
};

const RATTLE: &str = "3237c1496bb7566637d2bacf51c67d8c984d4e56";
const CRATES: [&str; 3] = ["flow", "layout", "script"];
const PACKAGES: [&str; 4] = ["lox_core", "rats_layout", "rats_flow", "rats_script"];

/// Prove the actual Rust bodies with direct Rattle annotations. A deliberately
/// faulty transition has to fail the named goal on the same offline worker.
fn local_contracts(source: &str, good: &str, bad: &str, goal: &str) -> Result<()> {
    let mut text = String::from("#![dialect(Rust)]\n");
    for line in source.lines() {
        if let Some(clause) = line.strip_prefix("//% ") {
            ensure!(
                clause == "#[total]" || clause.starts_with("ensures "),
                "unexpected direct rule"
            );
            text.push_str(clause);
        } else {
            text.push_str(line);
        }
        text.push('\n');
    }
    ensure!(
        text.matches(good).count() == 1,
        "missing unique mutation site"
    );
    let dir = tempfile::tempdir()?;
    let root = dir.path();
    fs::create_dir(root.join("proofs"))?;
    fs::write(
        root.join("proofs/Lib.antt"),
        include_str!("../proofs/Lib.antt"),
    )?;
    fs::create_dir(root.join("src"))?;
    fs::write(
        root.join("rat.toml"),
        "[package]\nname = \"lox_laws\"\nversion = \"0.1.0\"\n[dependencies]\n",
    )?;
    for (src, expect) in [(text.clone(), true), (text.replacen(good, bad, 1), false)] {
        fs::write(root.join("src/lib.rt"), src)?;
        let run = Command::new("rat")
            .current_dir(root)
            .args(["--offline", "prove", "--json"])
            .output()?;
        let report: Value = serde_json::from_slice(&run.stdout)
            .with_context(|| String::from_utf8_lossy(&run.stderr).into_owned())?;
        let package = &report["packages"][0];
        ensure!(
            report["rattle"] == RATTLE
                && report["packages"]
                    .as_array()
                    .is_some_and(|xs| xs.len() == 1)
                && package["name"] == "lox_laws"
                && run.status.success() == expect
                && package["proved"] == expect,
            "{report}"
        );
        if !expect {
            let log = package["log"].as_str().context("missing refusal")?;
            ensure!(
                log.contains(&format!("from Rattle.lox_laws.crate.needs use {goal}-goal"))
                    && (log.contains("the goal does not follow.")
                        || log.contains("has goals that its tactic doesn't prove")),
                "mutation did not fail the intended rule {goal}: {log}"
            );
        }
    }
    Ok(())
}

#[test]
#[ignore = "requires Rat with offline Rattle"]
fn definedness_laws() -> Result<()> {
    local_contracts(
        include_str!("../src/definedness.rs"),
        "nonzero && (!minimum || !minus_one)\n}",
        "nonzero\n}",
        "valid_quotient-returns-clause-exact",
    )
}

#[test]
#[ignore = "requires Rat with offline Rattle"]
fn lifetime_laws() -> Result<()> {
    local_contracts(
        include_str!("../src/lifetime.rs"),
        "dynamic && live && paired\n}",
        "dynamic && live\n}",
        "valid_delete-returns-clause-exact",
    )
}

#[test]
#[ignore = "requires Rat with offline Rattle"]
fn synchronization_laws() -> Result<()> {
    local_contracts(
        include_str!("../src/synchronization.rs"),
        "release && acquire && reads_store\n}",
        "release && reads_store\n}",
        "synchronizes-returns-clause-exact",
    )
}

fn output(cmd: &mut Command) -> Result<Vec<u8>> {
    let result = cmd.output().with_context(|| format!("running {cmd:?}"))?;
    ensure!(
        result.status.success(),
        "{cmd:?}\n{}\n{}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
    Ok(result.stdout)
}

fn pin(source: &str) -> Result<&str> {
    let (rev, resolved) = source
        .strip_prefix("git+https://github.com/querygraph/rats?rev=")
        .and_then(|s| s.split_once('#'))
        .context("pin each Rats dependency to a full Git revision")?;
    ensure!(
        rev == resolved && rev.len() == 40 && rev.bytes().all(|b| b.is_ascii_hexdigit()),
        "Rats pin differs from resolved revision: {source}"
    );
    Ok(rev)
}

fn locked_rats() -> Result<(PathBuf, String)> {
    let host = String::from_utf8(output(
        Command::new("rustc").args(["--print", "host-tuple"]),
    )?)?;
    let meta: Value = serde_json::from_slice(&output(Command::new(env!("CARGO")).args([
        "metadata",
        "--locked",
        "--format-version=1",
        "--filter-platform",
        host.trim(),
    ]))?)?;
    let packages = meta["packages"].as_array().context("no packages")?;
    let mut locked = None;
    for name in CRATES {
        let crate_name = format!("rats-{name}");
        let mut matches = packages.iter().filter(|p| p["name"] == crate_name);
        let p = matches.next().context("missing Rats dependency")?;
        ensure!(matches.next().is_none(), "multiple versions of rats-{name}");
        let rev = pin(p["source"].as_str().context("expected Git source")?)?;
        let manifest = Path::new(p["manifest_path"].as_str().context("missing manifest")?);
        let root = manifest.ancestors().nth(3).context("missing Rats root")?;
        let dir = root.join("crates").join(name);
        let lib = p["targets"]
            .as_array()
            .context("no targets")?
            .iter()
            .find(|t| t["kind"][0] == "lib")
            .context("no library")?;
        ensure!(
            manifest == dir.join("Cargo.toml")
                && Path::new(lib["src_path"].as_str().context("no library path")?)
                    == dir.join("src/lib.rs"),
            "unexpected library root for rats-{name}"
        );
        let location = (root.to_path_buf(), rev.to_owned());
        ensure!(
            locked.get_or_insert(location.clone()) == &location,
            "use one Rats revision"
        );
    }
    locked.context("no shared crates")
}

type Sources = BTreeMap<PathBuf, Vec<u8>>;

fn sources(root: &Path, inputs: &[&str]) -> Result<Sources> {
    fn read(root: &Path, path: &Path, files: &mut Sources) -> Result<()> {
        let kind = path.symlink_metadata()?.file_type();
        if kind.is_dir() {
            for entry in fs::read_dir(path)? {
                let child = entry?.path();
                if path == root && (child.ends_with(".git") || child.ends_with(".cargo-ok")) {
                    continue;
                }
                read(root, &child, files)?;
            }
        } else {
            ensure!(kind.is_file(), "unexpected proof input {}", path.display());
            files.insert(path.strip_prefix(root)?.to_owned(), fs::read(path)?);
        }
        Ok(())
    }
    let mut files = Sources::new();
    for input in inputs {
        read(root, &root.join(input), &mut files)?;
    }
    Ok(files)
}

fn check_proof(report: &Value) -> Result<Vec<String>> {
    ensure!(report["rattle"] == RATTLE, "unexpected Rattle revision");
    let packages = report["packages"].as_array().context("no packages")?;
    ensure!(
        packages.len() == PACKAGES.len(),
        "incomplete proof: {report}"
    );
    let mut proved = Vec::new();
    for p in packages {
        let name = p["name"].as_str().context("unnamed package")?;
        ensure!(p["proved"] == true, "missing proof of {name}: {report}");
        proved.push(name.to_owned());
    }
    for name in PACKAGES {
        ensure!(proved.iter().any(|p| p == name), "missing {name}: {report}");
    }
    Ok(proved)
}

fn prove_core(rats: &Path) -> Result<Vec<String>> {
    let lox = rats.with_file_name("lox");
    let inputs = ["rat.toml", "rat.lock", "src", "proofs"];
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let original = sources(root, &inputs)?;
    for (path, bytes) in &original {
        let dest = lox.join(path);
        fs::create_dir_all(dest.parent().unwrap())?;
        fs::write(dest, bytes)?;
    }
    let raw = output(Command::new("rat").current_dir(&lox).args([
        "--offline",
        "prove",
        "--locked",
        "--json",
    ]))?;
    ensure!(
        original == sources(root, &inputs)? && original == sources(&lox, &[""])?,
        "Lox inputs changed during proof"
    );
    let report = serde_json::from_slice(&raw)?;
    let proved = check_proof(&report)?;
    println!("{report}");
    // Ask Rat which inputs it actually resolved. Also check the proof preludes.
    output(
        Command::new("rat")
            .current_dir(&lox)
            .args(["--offline", "vendor"]),
    )?;
    for name in CRATES {
        let from_rat = lox.join("vendor").join(format!("rats_{name}"));
        let from_cargo = rats.join("crates").join(name);
        let inputs = ["src", "proofs", "rat.toml"];
        ensure!(
            sources(&from_rat, &inputs)? == sources(&from_cargo, &inputs)?,
            "Rat resolved different sources for rats-{name}"
        );
    }
    Ok(proved)
}

fn with_rats(run: impl FnOnce(&Path, &Path) -> Result<()>, reports: &[&str]) -> Result<()> {
    let (checkout, rev) = locked_rats()?;
    println!("Checking querygraph/rats@{rev}");
    let temp = tempfile::tempdir()?;
    let rats = temp.path().join("rats");
    let target = temp.path().join("target");
    let mut git = Command::new("git");
    let archive = output(
        git.current_dir(&checkout)
            .args(["archive", "--format=tar", &rev]),
    )?;
    tar::Archive::new(&archive[..]).unpack(&rats)?;
    let original = sources(&rats, &[""])?;
    let check = || -> Result<()> {
        ensure!(
            original == sources(&checkout, &[""])? && original == sources(&rats, &[""])?,
            "Rats inputs differ from the pinned commit {rev}"
        );
        Ok(())
    };
    check()?;
    run(&rats, &target)?;
    check()?;
    fs::create_dir_all("target")?;
    for file in reports {
        fs::copy(target.join(file), Path::new("target").join(file))?;
    }
    Ok(())
}

fn cargo(rats: &Path, target: &Path, action: &str) -> Command {
    let mut cmd = Command::new(env!("CARGO"));
    cmd.current_dir(rats)
        .env("CARGO_TARGET_DIR", target)
        .args([action, "--locked"]);
    cmd
}

fn run(cmd: &mut Command) -> Result<()> {
    let status = cmd.status()?;
    ensure!(status.success(), "{cmd:?}: {status}");
    Ok(())
}

fn probes(rats: &Path, target: &Path, suite: &str) -> Result<()> {
    let mut test = cargo(rats, target, "test");
    test.args(["--test", suite, "--"]);
    run(test.args(["--ignored", "--nocapture", "--test-threads=1"]))
}

#[test]
#[ignore = "requires Rat with the offline Rattle toolchain"]
fn prove() -> Result<()> {
    with_rats(
        |rats, target| {
            prove_core(rats)?;
            run(cargo(rats, target, "test").arg("--workspace"))?;
            probes(rats, target, "rattle")
        },
        &[],
    )
}

#[test]
#[ignore = "requires Rat with the offline Rattle toolchain"]
fn compatibility() -> Result<()> {
    with_rats(
        |rats, target| probes(rats, target, "compatibility"),
        &["rattle.json"],
    )
}

#[test]
#[ignore = "requires Rat with script support and an offline Rattle worker"]
fn den_script() -> Result<()> {
    with_rats(
        |rats, target| {
            let proved = prove_core(rats)?;
            let mut test = cargo(rats, target, "test");
            test.env("RATS_EXPECTED", PACKAGES.join("\n"));
            test.env("RATS_PROVED", proved.join("\n"));
            test.args(["--test", "den_script", "--", "--ignored", "--nocapture"]);
            run(&mut test)
        },
        &[],
    )
}

#[test]
#[ignore = "requires Rox and the pinned Rattle toolchain"]
fn rox() -> Result<()> {
    let reports = [
        "flow.rs.rox.json",
        "layout.rs.rox.json",
        "script.rs.rox.json",
        "definedness.rs.rox.json",
        "lifetime.rs.rox.json",
        "synchronization.rs.rox.json",
    ];
    with_rats(
        |rats, target| {
            for (name, report) in CRATES.into_iter().zip(reports) {
                let mut checker = cargo(rats, target, "run");
                checker.args(["--quiet", "--bin", "check-rox", "--"]);
                checker.args(["--crate", &format!("crates/{name}"), "--out"]);
                run(checker.arg(target.join(report)))?;
            }
            for module in ["definedness", "lifetime", "synchronization"] {
                let mut checker = cargo(rats, target, "run");
                checker.args(["--quiet", "--bin", "check-rox", "--"]);
                checker.arg(Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("src/{module}.rs")));
                run(checker
                    .arg("--out")
                    .arg(target.join(format!("{module}.rs.rox.json"))))?;
            }
            Ok(())
        },
        &reports,
    )
}

#[test]
fn reject_incomplete_proofs_and_changed_inputs() -> Result<()> {
    let mut report = serde_json::json!({"rattle": RATTLE, "packages": [
        {"name":"rats_layout","proved":true}, {"name":"rats_flow","proved":true},
        {"name":"lox_core","proved":true}, {"name":"rats_script","proved":true}
    ]});
    check_proof(&report)?;
    let mut old = report.clone();
    old["packages"].as_array_mut().unwrap().pop();
    assert!(check_proof(&old).is_err());
    report["packages"][0]["proved"] = false.into();
    assert!(check_proof(&report).is_err());
    report["packages"][0]["proved"] = true.into();
    report["packages"][1]["name"] = "rats_layout".into();
    assert!(check_proof(&report).is_err());
    let error = with_rats(
        |rats, _| {
            fs::write(rats.join("crates/layout/src/extra.rs"), "")?;
            Ok(())
        },
        &[],
    )
    .unwrap_err();
    ensure!(
        error.to_string().contains("differ from the pinned commit"),
        "{error}"
    );
    Ok(())
}
