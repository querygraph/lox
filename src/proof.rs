//! Build a closed AnTT project, then require both kernels to report the
//! exact selected claims, with no axioms or native extensions.
use crate::{
    ir::{Function, ty},
    word,
};
use anyhow::{Context, Result, bail, ensure};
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

pub fn project(dir: &Path, fs: &[Function], spec: Option<&str>, proof: Option<&str>) -> Result<()> {
    let root = dir.join("src");
    fs::create_dir(&root)?;
    fs::write(dir.join("antt-project.json"), "{\"name\":\"lux\"}\n")?;
    let mut library = word::library();
    // Numerals are abbreviations for the same explicit little-endian bit
    // trees as in Code. No arithmetic or literal oracle enters the kernel.
    for name in Regex::new(r"\blit(?:32|64)_[a-fA-F0-9]+\b")?
        .find_iter(spec.unwrap_or(""))
        .map(|m| m.as_str())
        .collect::<BTreeSet<_>>()
    {
        let value = crate::reverse::numeral(name).context("out of range AnTT numeral")?;
        library.push_str(&format!(
            "\nabbrev pub {name} : W{}\n{name} = {}\n",
            value.bits,
            word::render(&value, &mut BTreeSet::new())
        ));
    }
    fs::write(root.join("Word.antt"), library)?;
    fs::write(root.join("Code.antt"), word::model(fs))?;
    let mut lib = String::from("pub mod Word\npub mod Code\n");
    if let Some(spec) = spec {
        fs::write(root.join("Spec.antt"), spec)?;
        lib.push_str("pub mod Spec\npub mod Goals\n");
        if let Some(proof) = proof {
            fs::write(root.join("Proof.antt"), proof)?;
            lib.push_str("pub mod Proof\n");
        }
        let types = fs
            .iter()
            .flat_map(|f| &f.inputs)
            .map(|n| ty(*n))
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect::<Vec<_>>()
            .join(", ");
        let mut goals = format!("use lux.Code\nuse lux.Spec\nfrom lux.Word use Same, {types}\n");
        let authored = Regex::new(r"(?m)^pub proof_(\w+)\s*:")?
            .captures_iter(proof.unwrap_or(""))
            .map(|c| c[1].to_owned())
            .collect::<BTreeSet<_>>();
        for f in fs {
            let name = &f.name;
            let params = word::params(f, true);
            let args = word::params(f, false);
            goals.push_str(&format!("\nabbrev pub Goal_{name} : Type 0\nGoal_{name} = {params} → Same (Code.{name} {args}) (Spec.{name} {args})\n"));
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
        if [ "$status" = 1 ]; then echo "Lux: AnTT refused"; fi
        exit "$status"
    }
}
run "$antt" check -j 2 src
echo "----- Lux replay -----"
run "$core" --kernel both -j 2 "$@" cache
test "$binaries" = "$(sha256sum "$antt" "$core")"
"#;

pub fn evidence(log: &str, claims: &[String]) -> Result<Vec<String>> {
    let (_, kernel) = log
        .rsplit_once("----- Lux replay -----\n")
        .context("missing kernel replay")?;
    let kernels = kernel
        .lines()
        .filter_map(|s| s.strip_prefix("kernel: "))
        .collect::<Vec<_>>();
    ensure!(
        kernels == ["new", "proved"]
            && kernel.ends_with("\npassed\n")
            && kernel
                .matches("not checked: 0 files with statements alone, 0 second files")
                .count()
                == 2
            && kernel.contains(
                "native extensions enabled: none; items that took an answer from native code: 0"
            ),
        "incomplete AnTT kernel replay"
    );
    let rx = Regex::new(
        r#"(?m)^"(lux\.checked_\w+)" : "lux\.Goals\.Goal_(\w+)"\n-- it rests on \d+ other items?; items that took an answer from native code: 0; axioms: none$"#,
    )?;
    let mut shown = BTreeSet::new();
    for c in rx.captures_iter(kernel) {
        ensure!(
            c[1] == format!("lux.checked_{}", &c[2]) && shown.insert(c[1].to_string()),
            "unexpected or duplicate theorem"
        );
    }
    ensure!(
        shown.len() == claims.len() && claims.iter().all(|c| shown.contains(c)),
        "missing proof or unexpected trust report"
    );
    let hashes = Regex::new(r"(?m)^([a-f0-9]{64})  ")?
        .captures_iter(log)
        .map(|c| c[1].to_string())
        .collect::<Vec<_>>();
    ensure!(hashes.len() == 2, "missing AnTT executable hashes");
    Ok(hashes)
}

pub fn replay(dir: &Path, claims: &[String], timeout: u64) -> Result<Vec<String>> {
    let portable = env::var_os("LUX_ANTT_IMAGE");
    let container = env::var("ANTT_CONTAINER").ok().or_else(|| {
        if env::var_os("ANTT").is_some() || cfg!(target_os = "linux") {
            None
        } else {
            Some("vox-antt-61008ed2".into())
        }
    });
    let docker = container.as_deref().filter(|s| !s.is_empty());
    let tool = |key: &str, name: &str| -> Result<String> {
        if portable.is_some() {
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
    let mut cmd = if let Some(path) = &portable {
        crate::portable::launch(Path::new(path))?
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
        "lux",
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
    if status.code() == Some(1) && log.ends_with("Lux: AnTT refused\n") {
        return Err(Refused(log).into());
    }
    ensure!(status.success(), "AnTT replay failed\n{log}");
    let hashes = evidence(&log, claims)?;
    if portable.is_some() {
        ensure!(
            hashes == crate::portable::TOOLS,
            "portable kernel hashes changed"
        );
    }
    Ok(hashes)
}
