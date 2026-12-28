//! End-to-end tests exercise the linked program. Results remain separate
//! from universal claims, and an empty or different fixture set fails.
use crate::digest;
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    io::Seek,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::atomic::{AtomicUsize, Ordering},
    time::Duration,
};
use wait_timeout::ChildExt;

// Hash of the sorted "<sha256> <relative filename>\n" inventory, including
// names and thus the expected verdict class. Also works on older checkouts
// without tests/arena.txt.
const ARENA: &str = "fc5bcdaefc45c3e5eb2fec902b654dc7da0adcfe27cd653dba6d04818db9cab8";
const PINS: &str = "f51282d218a5497062c0ce222f74ea4f6f9800ad439636920e5f0435dc061b9a";

fn files(root: &Path, current: &Path, items: &mut BTreeMap<String, String>) -> Result<()> {
    for e in fs::read_dir(current).with_context(|| format!("reading {}", current.display()))? {
        let e = e?;
        let path = e.path();
        if e.file_type()?.is_dir() {
            files(root, &path, items)?;
        } else if path.extension().is_some_and(|s| s == "ndjson") {
            ensure!(
                e.file_type()?.is_file(),
                "expected an ordinary file at {}",
                path.display()
            );
            let rel = path.strip_prefix(root)?.to_str().context("fixture name")?;
            items.insert(rel.into(), digest(fs::read(&path)?));
        }
    }
    Ok(())
}

pub struct Case {
    pub name: String,
    pub path: PathBuf,
    pub expected: Option<i32>,
    pub hash: String,
}

pub fn fixtures(root: &Path) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    for (set, want) in [("arena", ARENA), ("pins", PINS)] {
        let dir = root.join(".data").join(set);
        let mut items = BTreeMap::new();
        files(&dir, &dir, &mut items)?;
        let manifest = items
            .iter()
            .map(|(name, hash)| format!("{hash} {name}\n"))
            .collect::<String>();
        let found = digest(&manifest);
        ensure!(
            !items.is_empty() && found == want,
            "{set} fixtures missing, changed or added. Expected {want}, found {found}"
        );
        if set == "arena" && root.join("tests/arena.txt").exists() {
            ensure!(
                fs::read_to_string(root.join("tests/arena.txt"))? == manifest,
                "release manifest and Arena fixtures disagree"
            );
        }
        for (name, hash) in items {
            let expected = if set == "pins" || name.starts_with("good/") {
                Some(0)
            } else if name.starts_with("bad/") {
                Some(1)
            } else if name.starts_with("either/") {
                None
            } else {
                bail!("unknown verdict class {name}")
            };
            cases.push(Case {
                name: format!("{set}/{name}"),
                path: dir.join(name),
                expected,
                hash,
            });
        }
    }
    Ok(cases)
}

pub fn run(command: &mut Command, seconds: u64) -> Result<(i32, String)> {
    for (key, _) in std::env::vars_os() {
        if key.to_string_lossy().starts_with("PLU_") && !command.get_envs().any(|(k, _)| k == key) {
            command.env_remove(key);
        }
    }
    let mut log = tempfile::tempfile()?;
    let mut child = command
        .stdin(Stdio::null())
        .stdout(log.try_clone()?)
        .stderr(log.try_clone()?)
        .spawn()
        .with_context(|| format!("starting {command:?}"))?;
    let Some(status) = child.wait_timeout(Duration::from_secs(seconds))? else {
        let _ = child.kill();
        let _ = child.wait();
        bail!("{command:?} timed out after {seconds}s")
    };
    log.rewind()?;
    let bytes = std::io::read_to_string(log)?;
    let code = status
        .code()
        .with_context(|| format!("{command:?} {status}\n{bytes}"))?;
    ensure!(
        !bytes.contains("Sanitizer")
            && !bytes.contains("runtime error:")
            && !bytes.contains("DISAGREE:"),
        "{command:?} identified an error\n{bytes}"
    );
    Ok((code, bytes))
}

#[derive(Copy, Clone)]
pub enum Mode {
    Default,
    Reference,
    Both,
    Parallel,
    General,
}
impl Mode {
    pub fn name(self) -> &'static str {
        match self {
            Self::Default => "default",
            Self::Reference => "reference",
            Self::Both => "both",
            Self::Parallel => "parallel",
            Self::General => "general",
        }
    }
    pub fn apply(self, cmd: &mut Command) {
        match self {
            Self::Reference => {
                cmd.env("PLU_FAST", "0");
            }
            Self::Both => {
                cmd.env("PLU_BOTH", "1");
            }
            Self::General => {
                cmd.env("PLU_READER", "general");
            }
            _ => {}
        }
        cmd.args([
            "-j",
            if matches!(self, Self::Parallel) {
                "4"
            } else {
                "1"
            },
        ]);
    }
}

fn verdict(case: &Case, code: i32) -> bool {
    matches!(code, 0 | 1) && case.expected.is_none_or(|e| e == code)
}

pub fn check(
    cases: &[Case],
    exe: &Path,
    modes: &[Mode],
    jobs: usize,
    timeout: u64,
) -> Result<Value> {
    check_with_profile(cases, exe, modes, jobs, timeout, None)
}

pub fn check_with_profile(
    cases: &[Case],
    exe: &Path,
    modes: &[Mode],
    jobs: usize,
    timeout: u64,
    profiles: Option<&Path>,
) -> Result<Value> {
    ensure!(
        jobs > 0 && jobs <= 32 && !cases.is_empty() && !modes.is_empty(),
        "expected 1 to 32 workers and a non-empty suite"
    );
    let next = &AtomicUsize::new(0);
    let mut rows =
        std::thread::scope(|s| {
            let mut workers = vec![];
            for worker in 0..jobs.min(cases.len()) {
                workers.push(s.spawn(move || -> Result<Vec<Value>> {
                    let mut rows = Vec::new();
                    while let Some(case) = cases.get(next.fetch_add(1, Ordering::Relaxed)) {
                        let mut data =
                            json!({"file":case.name,"sha256":case.hash,"expected":case.expected});
                        let mut first = None;
                        for mode in modes {
                            let mut cmd = Command::new(exe);
                            mode.apply(&mut cmd);
                            if let Some(p) = profiles {
                                // Separate merge pools per worker avoid concurrent
                                // writers. LLVM merges repeated runs for this worker.
                                cmd.env(
                                    "LLVM_PROFILE_FILE",
                                    p.join(format!("worker-{worker}-%m.profraw")),
                                );
                            }
                            let (code, output) = run(cmd.arg(&case.path), timeout)?;
                            ensure!(
                                verdict(case, code),
                                "{} in {} mode: expected {:?}, got {code}\n{output}",
                                case.name,
                                mode.name(),
                                case.expected
                            );
                            ensure!(
                                first.is_none_or(|f| f == code),
                                "{} changed verdict in {} mode",
                                case.name,
                                mode.name()
                            );
                            first = Some(code);
                            if matches!(mode, Mode::Both) && code == 0 {
                                ensure!(
                                    output.lines().any(|l| l.starts_with("both: ")
                                        && l.contains(", 0 disagreements,")),
                                    "{} returned success without both-kernel evidence",
                                    case.name
                                );
                            }
                            data[mode.name()] = json!(code);
                        }
                        rows.push(data);
                    }
                    Ok(rows)
                }));
            }
            let mut rows = Vec::new();
            for w in workers {
                rows.extend(
                    w.join()
                        .map_err(|_| anyhow::anyhow!("checker worker panicked"))??,
                );
            }
            Ok::<_, anyhow::Error>(rows)
        })?;
    ensure!(rows.len() == cases.len(), "missing results");
    rows.sort_by(|a, b| a["file"].as_str().cmp(&b["file"].as_str()));
    Ok(Value::Array(rows))
}

/// The six "either" fixtures have no single expected result, but changing
/// compilation mode must still preserve their verdicts.
pub fn check_against(dir: &Path, results: &Value) -> Result<()> {
    let release: Value = serde_json::from_slice(&fs::read(dir.join("arena.json"))?)?;
    let want = release.as_array().context("release suite")?;
    let got = results.as_array().context("second suite")?;
    ensure!(
        want.len() == got.len() && !want.is_empty(),
        "incomplete second suite"
    );
    for (a, b) in want.iter().zip(got) {
        ensure!(
            a["file"] == b["file"] && a["sha256"] == b["sha256"] && a["both"] == b["both"],
            "verdict or fixture changed for {}",
            a["file"]
        );
    }
    Ok(())
}

pub fn matrix(root: &Path, dir: &Path, jobs: usize, timeout: u64) -> Result<Value> {
    let cases = fixtures(root)?;
    let modes = [
        Mode::Default,
        Mode::Reference,
        Mode::Both,
        Mode::Parallel,
        Mode::General,
    ];
    let results = check(&cases, &dir.join("pluplu"), &modes, jobs, timeout)?;
    fs::write(dir.join("arena.json"), serde_json::to_vec_pretty(&results)?)?;
    ensure!(fixtures(root)?.len() == cases.len(), "changed fixtures");
    let count = |prefix: &str| cases.iter().filter(|c| c.name.starts_with(prefix)).count();
    Ok(
        json!({"cases":cases.len(),"good":count("arena/good/"),"bad":count("arena/bad/"),"either":count("arena/either/"),
        "preludes":count("pins/"),"runs":cases.len()*modes.len(),"modes":modes.map(Mode::name),
        "arena_manifest_sha256":ARENA,"prelude_manifest_sha256":PINS}),
    )
}

fn hash_file(file: &Path) -> Result<String> {
    use sha2::{Digest, Sha256};
    let mut state = Sha256::new();
    std::io::copy(&mut fs::File::open(file)?, &mut state)?;
    Ok(format!("{:x}", state.finalize()))
}

pub fn exports(paths: &[PathBuf], dir: &Path, jobs: usize, timeout: u64) -> Result<Value> {
    ensure!((1..=32).contains(&jobs), "expected 1 to 32 workers");
    let stats = regex::Regex::new(
        r"(?m)^both: (\d+) records, (\d+) accepted by the fast kernel, (\d+) by both, (\d+) given up by the fast kernel and accepted, 0 rejected, 0 skipped, 0 undecided, 0 disagreements, 0 without evidence$",
    )?;
    let mut rows = vec![];
    for path in paths {
        let path = path.canonicalize()?;
        ensure!(path.is_file(), "expected an export file");
        let initial = hash_file(&path)?;
        let (status, log) = run(
            Command::new(dir.join("pluplu"))
                .env("PLU_BOTH", "1")
                .arg("-j")
                .arg(jobs.to_string())
                .arg(&path),
            timeout,
        )?;
        ensure!(
            status == 0,
            "PluPlu exited {status} for {}\n{log}",
            path.display()
        );
        let found = stats
            .captures(&log)
            .with_context(|| format!("incomplete dual-kernel report\n{log}"))?;
        let records = found[1].parse::<u64>()?;
        let agreed = found[3].parse::<u64>()?;
        ensure!(
            records > 0 && found[2] == found[3] && agreed <= records,
            "invalid dual-kernel counts"
        );
        ensure!(hash_file(&path)? == initial, "export changed during check");
        rows.push(json!({"input":path,"sha256":initial,"records":records,"accepted_by_both":agreed,"disagreements":0,"report":&found[0]}));
    }
    Ok(Value::Array(rows))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn declines_and_crashes_are_never_valid() {
        let mut c = Case {
            name: "test".into(),
            path: PathBuf::new(),
            expected: None,
            hash: String::new(),
        };
        assert!(verdict(&c, 0) && verdict(&c, 1));
        for code in [-1, 2, 3, 134] {
            assert!(!verdict(&c, code));
        }
        c.expected = Some(1);
        assert!(!verdict(&c, 0) && verdict(&c, 1));
    }
}
