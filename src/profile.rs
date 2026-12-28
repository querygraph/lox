//! Source-based coverage of a separate Clang build. Keep executed regions
//! and per-instantiation entry gaps separate from FTLC translation and proofs.
use crate::{arena, frontend, project};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{env, fs, path::Path, process::Command};

fn summary(root: &Path, data: &Value, runs: usize, dir: &Path) -> Result<Value> {
    ensure!(
        data["type"] == "llvm.coverage.json.export",
        "not an LLVM coverage export"
    );
    let row = &data["data"][0];
    let mut files = json!({});
    for file in row["files"]
        .as_array()
        .context("missing instrumented files")?
    {
        let path = Path::new(file["filename"].as_str().context("file name")?);
        let rel = path.strip_prefix(root)?.to_str().context("file name")?;
        ensure!(
            path.starts_with(root.join("src")),
            "non-project instrumentation"
        );
        files[rel] = file["summary"].clone();
    }
    ensure!(!files.as_object().unwrap().is_empty(), "no project files");
    let mut entries = Vec::new();
    let mut recorded = 0;
    for f in row["functions"]
        .as_array()
        .context("missing coverage functions")?
    {
        let path = Path::new(f["filenames"][0].as_str().context("entry file")?);
        let Ok(rel) = path.strip_prefix(root) else {
            continue;
        };
        let region = &f["regions"][0];
        let name = f["name"].as_str().context("function name")?;
        let count = f["count"].as_u64().context("entry count")?;
        if name == "main" {
            recorded += count;
        }
        entries.push(
            json!({"file":rel, "line":region[0],"column":region[1],"name":name,"entered":count>0}),
        );
    }
    ensure!(
        recorded == runs as u64,
        "profiles contain {recorded} main calls for {runs} runs"
    );
    entries.sort_by_cached_key(ToString::to_string);
    let result = json!({"files":files,"instantiations":entries,"summary":row["totals"]});
    fs::write(
        dir.join("executed.json"),
        serde_json::to_vec_pretty(&result)?,
    )?;
    Ok(result["summary"].clone())
}

pub fn measure(
    root: &Path,
    dir: &Path,
    jobs: usize,
    timeout: u64,
    exports: &[std::path::PathBuf],
) -> Result<Value> {
    let temp = tempfile::tempdir()?;
    let exe = temp.path().join("pluplu");
    let compiler = env::var_os("CLANGXX").unwrap_or_else(|| "clang++".into());
    let flags = [
        "-std=c++23",
        "-O2",
        "-fprofile-instr-generate",
        "-fcoverage-mapping",
    ];
    let version = String::from_utf8(frontend::output(Command::new(&compiler).arg("--version"))?)?;
    frontend::output(
        Command::new(&compiler)
            .args(flags)
            .args(project::read(root)?.units)
            .arg("-o")
            .arg(&exe),
    )?;
    let profiles = temp.path().join("profiles");
    fs::create_dir(&profiles)?;
    let cases = arena::fixtures(root)?;
    let modes = [
        arena::Mode::Both,
        arena::Mode::Parallel,
        arena::Mode::General,
    ];
    let rows = arena::check_with_profile(&cases, &exe, &modes, jobs, timeout, Some(&profiles))?;
    arena::check_against(dir, &rows)?;
    for path in exports {
        let mut cmd = Command::new(&exe);
        arena::Mode::Both.apply(&mut cmd);
        cmd.env("LLVM_PROFILE_FILE", profiles.join("export-%m.profraw"));
        let (code, log) = arena::run(cmd.arg(path), timeout)?;
        ensure!(
            code == 0 && log.contains(", 0 disagreements,"),
            "instrumented export failed\n{log}"
        );
    }
    let runs = cases.len() * modes.len() + exports.len();
    let profdata = env::var_os("LLVM_PROFDATA").unwrap_or_else(|| "llvm-profdata".into());
    let cov = env::var_os("LLVM_COV").unwrap_or_else(|| "llvm-cov".into());
    let merged = temp.path().join("merged.profdata");
    frontend::output(
        Command::new(profdata)
            .args(["merge", "-sparse", "-o"])
            .arg(&merged)
            .arg(&profiles),
    )?;
    let raw = frontend::output(
        Command::new(cov)
            .arg("export")
            .arg(&exe)
            .arg("-instr-profile")
            .arg(&merged)
            .arg("--skip-expansions")
            .arg(root.join("src")),
    )?;
    let totals = summary(root, &serde_json::from_slice(&raw)?, runs, dir)?;
    Ok(
        json!({"compiler":version.lines().next(),"flags":flags,"runs":runs,"modes":modes.map(arena::Mode::name),
        "summary":totals,"details":"executed.json"}),
    )
}
