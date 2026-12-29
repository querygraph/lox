//! Build a closed AnTT project, then require both kernels to report the
//! exact selected claims, with no axioms or native extensions.
use anyhow::{Context, Result, bail, ensure};
use lox::{
    ir::{Function, ty},
    reverse, script, word,
};
use regex::Regex;
use std::{
    collections::BTreeSet,
    env, fmt, fs,
    io::{Seek, Write},
    path::Path,
    process::{Command, Stdio},
    time::Duration,
};
use wait_timeout::ChildExt;

pub(super) fn base(dir: &Path, spec: Option<&str>) -> Result<()> {
    let root = dir.join("src");
    fs::create_dir(&root)?;
    fs::write(dir.join("antt-project.json"), "{\"name\":\"lox\"}\n")?;
    let mut library = word::library();
    // Numerals are abbreviations for the same explicit little-endian bit
    // trees as in Code. No arithmetic or literal oracle enters the kernel.
    for name in Regex::new(r"\blit(?:8|16|32|64)_[a-fA-F0-9]+\b")?
        .find_iter(spec.unwrap_or(""))
        .map(|m| m.as_str())
        .collect::<BTreeSet<_>>()
    {
        let value = reverse::numeral(name).context("out of range AnTT numeral")?;
        library.push_str(&format!(
            "\nabbrev pub {name} : W{}\n{name} = {}\n",
            value.bits,
            word::render(&value, &mut BTreeSet::new())
        ));
    }
    fs::write(root.join("Word.antt"), library)?;
    if let Some(spec) = spec {
        fs::write(root.join("Spec.antt"), spec)?;
    }
    Ok(())
}

pub fn project(dir: &Path, fs: &[Function], spec: Option<&str>, proof: Option<&str>) -> Result<()> {
    base(dir, spec)?;
    let root = dir.join("src");
    fs::write(root.join("Code.antt"), word::model(fs))?;
    let mut lib = String::from("pub mod Word\npub mod Code\n");
    if spec.is_some() {
        lib.push_str("pub mod Spec\npub mod Goals\n");
        if let Some(proof) = proof {
            fs::write(root.join("Proof.antt"), proof)?;
            lib.push_str("pub mod Proof\n");
        }
        let types = fs
            .iter()
            .flat_map(|f| &f.inputs)
            .map(|n| ty(*n))
            .chain(["Same".to_string()])
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect::<Vec<_>>()
            .join(", ");
        let mut goals = format!("use lox.Code\nuse lox.Spec\nfrom lox.Word use {types}\n");
        let authored = Regex::new(r"(?m)^pub proof_(\w+)\s*:")?
            .captures_iter(proof.unwrap_or(""))
            .map(|c| c[1].to_owned())
            .collect::<BTreeSet<_>>();
        for f in fs {
            let name = &f.name;
            let params = word::quantifiers(f);
            let args = word::params(f, false);
            goals.push_str(&format!("\nabbrev pub Goal_{name} : Type 0\nGoal_{name} = {params}Same (Code.{name} {args}) (Spec.{name} {args})\n"));
            lib.push_str(&format!("\nchecked_{name} : Goals.Goal_{name}\n"));
            if authored.contains(name) {
                lib.push_str(&format!("checked_{name} = Proof.proof_{name}\n"));
            } else {
                lib.push_str(&format!("checked_{name} {args} = Word.same\n"));
            }
        }
        fs::write(root.join("Goals.antt"), goals)?;
    }
    fs::write(root.join("Lib.antt"), lib)?;
    Ok(())
}

#[derive(Debug)]
pub struct Refused(pub String);
impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}
impl std::error::Error for Refused {}

const RUN: &str = r#"
set -eu
work=$(mktemp -d)
trap 'rm -r -- "$work"' EXIT
cd "$work"
tar xf -
export ANTT_CACHE_DIR="$work/cache"
antt=$1
core=$2
shift 2
binaries=$(sha256sum "$antt" "$core")
echo "$binaries"
run() {
    "$@" || {
        status=$?
        if [ "$status" = 1 ]; then echo "Lox: AnTT refused"; fi
        exit "$status"
    }
}
run "$antt" check -j 2 src
echo "----- Lox replay -----"
run "$core" --kernel both -j 2 "$@" cache
test "$binaries" = "$(sha256sum "$antt" "$core")"
"#;

pub fn evidence(log: &str, claims: &[String]) -> Result<Vec<String>> {
    let (prefix, kernel) = log
        .split_once("\n----- Lox replay -----\n")
        .context("missing kernel replay")?;
    let hash = Regex::new(r"^([a-f0-9]{64})  .+$")?;
    let hashes = prefix
        .lines()
        .take(2)
        .filter_map(|s| hash.captures(s))
        .map(|c| c[1].to_owned())
        .collect::<Vec<_>>();
    ensure!(hashes.len() == 2, "missing AnTT executable hashes");

    // Each kernel reports on the same cache. Two clean summaries from the
    // first kernel cannot stand in for a missing or failed second check.
    // AnTT can schedule large proofs last. They still require a clean
    // "not checked" count, just like the rest of the module.
    let summary = Regex::new(concat!(
        r#"^"cache": ([1-9][0-9]*) modules? checked; "#,
        r"(?:left for last: [1-9][0-9]* large proofs?; )?",
        r"not checked: 0 files with statements alone, 0 second files with the same items",
        r"(?:; not read: [^;]+)?$",
    ))?;
    let mut lines = kernel
        .strip_suffix("\npassed\n")
        .context("kernel did not pass")?
        .lines();
    let mut modules = None;
    for name in ["kernel: new", "kernel: proved"] {
        ensure!(lines.next() == Some(name), "expected {name}");
        let (_, [count]) = summary
            .captures(lines.next().context("missing kernel summary")?)
            .context("incomplete AnTT kernel replay")?
            .extract();
        ensure!(
            *modules.get_or_insert(count) == count,
            "different kernel module counts"
        );
    }
    ensure!(
        Regex::new(r"^checked: [1-9][0-9]* items?$")?.is_match(lines.next().unwrap_or_default())
            && lines.next()
                == Some(
                    "native extensions enabled: none; items that took an answer from native code: 0"
                ),
        "incomplete AnTT kernel replay"
    );
    let signature = Regex::new(r#"^"(lox\.checked_\w+)" : "lox\.Goals\.Goal_(\w+)"$"#)?;
    let trusted = Regex::new(
        r"^-- it rests on [0-9]+ other items?; items that took an answer from native code: 0; axioms: none$",
    )?;
    let mut reported = 0;
    let mut shown = BTreeSet::new();
    while let Some(line) = lines.next() {
        if line.starts_with("\"lox.checked_") {
            reported += 1;
            let (_, [claim, goal]) = signature
                .captures(line)
                .context("invalid theorem signature")?
                .extract();
            ensure!(
                claim.strip_prefix("lox.checked_") == Some(goal),
                "wrong theorem goal"
            );
            let trust = lines.next().context("missing theorem trust report")?;
            if trusted.is_match(trust) {
                shown.insert(claim);
            }
        } else {
            ensure!(
                !["kernel:", "native extensions", "checked:", "-- it rests on"]
                    .iter()
                    .any(|prefix| line.starts_with(prefix))
                    && !line.contains("not checked:")
                    && !line.contains("axioms:")
                    && !matches!(line, "----- Lox replay -----" | "passed" | "failed"),
                "unexpected kernel report"
            );
        }
    }
    let expected = claims.iter().map(String::as_str).collect::<BTreeSet<_>>();
    ensure!(
        script::complete(claims.len() as u64, reported, shown.len() as u64) && shown == expected,
        "missing proof or unexpected trust report"
    );
    Ok(hashes)
}

pub fn replay(dir: &Path, claims: &[String], timeout: u64) -> Result<Vec<String>> {
    let archive = env::var_os("LOX_ANTT_IMAGE");
    let container = env::var("ANTT_CONTAINER").ok();
    let docker = container.as_deref().filter(|s| !s.is_empty());
    // A named, long-lived container can disappear when Docker restarts.
    // Use the same pinned, one-shot image as the editor on macOS.
    let portable = archive.is_some()
        || (cfg!(target_os = "macos")
            && container.is_none()
            && env::var_os("ANTT").is_none()
            && env::var_os("ANTT_CORE").is_none());
    let tool = |key: &str, name: &str| -> Result<String> {
        if portable {
            return Ok(format!("/antt/bin/{name}"));
        }
        if let Ok(s) = env::var(key) {
            return Ok(s);
        }
        if docker.is_some() {
            return Ok(format!("/home/vox/tools/{name}"));
        }
        let path = env::split_paths(&env::var_os("PATH").unwrap_or_default())
            .map(|p| p.join(name))
            .find(|p| p.is_file())
            .with_context(|| format!("set {key} or ANTT_CONTAINER"))?;
        Ok(path.canonicalize()?.display().to_string())
    };
    let mut cmd = if portable {
        crate::portable::launch(archive.as_deref().map(Path::new))?
    } else if let Some(c) = docker {
        let mut cmd = Command::new("docker");
        cmd.args(["exec", "-i", c, "sh"]);
        cmd
    } else {
        Command::new("sh")
    };
    cmd.args([
        "-c",
        RUN,
        "lox",
        &tool("ANTT", "antt")?,
        &tool("ANTT_CORE", "antt-core")?,
    ]);
    for name in claims {
        cmd.args(["--show", name]);
    }
    let mut archive = tar::Builder::new(tempfile::tempfile()?);
    archive.append_path_with_name(dir.join("antt-project.json"), "antt-project.json")?;
    archive.append_dir_all("src", dir.join("src"))?;
    let mut input = archive.into_inner()?;
    input.rewind()?;
    let mut file = tempfile::tempfile()?;
    let mut child = cmd
        .stdin(input)
        .stdout(Stdio::from(file.try_clone()?))
        .stderr(Stdio::from(file.try_clone()?))
        .spawn()
        .context("starting AnTT")?;
    let Some(status) = child.wait_timeout(Duration::from_secs(timeout))? else {
        let _ = child.kill();
        let _ = child.wait();
        bail!("AnTT timed out after {timeout}s");
    };
    file.flush()?;
    file.rewind()?;
    let log = std::io::read_to_string(file)?;
    fs::write(dir.join("kernels.log"), &log)?;
    if status.code() == Some(1) && log.ends_with("Lox: AnTT refused\n") {
        return Err(Refused(log).into());
    }
    ensure!(status.success(), "AnTT replay failed\n{log}");
    let hashes = evidence(&log, claims)?;
    if portable {
        ensure!(
            hashes == crate::portable::TOOLS,
            "portable kernel hashes changed"
        );
    }
    Ok(hashes)
}
