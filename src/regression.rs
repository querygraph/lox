use crate::{arena, digest, frontend, project, vectors};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{fs, path::Path, process::Command};

fn success(cmd: &mut Command, timeout: u64) -> Result<String> {
    let (code, log) = arena::run(cmd, timeout)?;
    ensure!(code == 0, "{cmd:?} exited {code}\n{log}");
    Ok(log)
}

/// Compile each test driver against the actual production translation units.
pub fn drivers(root: &Path, ftlc: &Path, build: &Path, timeout: u64) -> Result<Value> {
    let tmp = tempfile::tempdir()?;
    let d = tmp.path();
    let mut evidence = json!({});
    for (name, objects) in [
        ("layout", &[][..]),
        ("terms", &["base", "bignum", "level", "ref_term"]),
        ("bignum", &["base", "bignum"]),
        ("level", &["base", "bignum", "level"]),
    ] {
        let driver = root.join(format!("tests/{name}_test.cpp"));
        let exe = d.join(name);
        let source = digest(fs::read(&driver)?);
        let mut compile = Command::new(ftlc);
        compile.args(frontend::FLAGS).arg(&driver);
        for object in objects {
            compile.arg(build.join(format!("{object}.o")));
        }
        frontend::output(compile.arg("-o").arg(&exe))?;
        let mut test = Command::new(&exe);
        let mut record = json!({"driver_sha256":source,"status":"passed"});
        let log = match name {
            "bignum" | "level" => {
                let input = if name == "bignum" {
                    vectors::bignums()
                } else {
                    vectors::levels()
                };
                let count = input.lines().count();
                let data = d.join(format!("{name}.txt"));
                fs::write(&data, &input)?;
                let out = success(test.arg(&data), timeout)?;
                record["cases"] = json!(count);
                record["input_sha256"] = json!(digest(&input));
                if name == "bignum" {
                    ensure!(
                        out.trim() == format!("{count} cases, 0 mismatches"),
                        "incomplete bignum verification: {out}"
                    );
                } else {
                    let oracle = root.join("tests/level_oracle.lean");
                    let lean = std::env::var_os("LEAN").unwrap_or_else(|| "lean".into());
                    let version = std::env::var("LOX_LEAN_VERSION")
                        .unwrap_or_else(|_| "+leanprover/lean4:v4.38.0-rc1".into());
                    let mut cmd = Command::new(lean);
                    if !version.is_empty() {
                        cmd.arg(&version);
                    }
                    let expected = success(cmd.arg("--run").arg(&oracle).arg(&data), timeout)?;
                    record["oracle"] = json!(version);
                    record["oracle_sha256"] = json!(digest(fs::read(oracle)?));
                    ensure!(
                        expected.lines().count() == count && out.lines().count() == count,
                        "expected {count} level results"
                    );
                    for ((case, want), got) in input.lines().zip(expected.lines()).zip(out.lines())
                    {
                        ensure!(
                            want == got,
                            "level disagreement for {case}: Lean gave {want}, FTLC PluPlu gave {got}"
                        );
                    }
                }
                out
            }
            "terms" => {
                let out = success(&mut test, timeout)?;
                ensure!(
                    out.contains("application keys and classes agree"),
                    "term test did not run"
                );
                out
            }
            _ => {
                let out = success(&mut test, timeout)?;
                if out.trim() == "no layouts here" {
                    record["status"] = json!("inactive on this target");
                } else {
                    ensure!(
                        out.trim().ends_with(", 0 differences"),
                        "layout disagreement: {out}"
                    );
                    let count = out
                        .split_whitespace()
                        .next()
                        .context("layout test count")?
                        .parse::<usize>()?;
                    ensure!(count > 0, "empty layout test");
                    record["cases"] = json!(count);
                }
                out
            }
        };
        ensure!(source == digest(fs::read(&driver)?), "test source changed");
        record["output_sha256"] = json!(digest(&log));
        evidence[name] = record;
    }
    Ok(evidence)
}

/// Check that the runtime actually reports undefined behavior on this
/// platform. In particular, FTLC's diagnostic can accompany a zero exit.
fn probe(compiler: &Path, flags: &[&str], d: &Path, timeout: u64) -> Result<()> {
    let file = d.join("probe.cpp");
    fs::write(
        &file,
        b"int main(int argc, char**) { volatile int limit = 2147483647; return limit + argc; }\n",
    )?;
    let exe = d.join("probe");
    frontend::output(
        Command::new(compiler)
            .args(flags)
            .arg(file)
            .arg("-o")
            .arg(&exe),
    )?;
    let failure = arena::run(&mut Command::new(exe), timeout)
        .err()
        .context("the sanitizer missed signed overflow")?;
    ensure!(
        failure
            .to_string()
            .contains("runtime error: signed integer overflow"),
        "missing signed overflow diagnostic from {}: {failure}",
        compiler.display()
    );
    Ok(())
}

pub fn sanitize(root: &Path, ftlc: &Path, dir: &Path, jobs: usize, timeout: u64) -> Result<Value> {
    let tmp = tempfile::tempdir()?;
    let exe = tmp.path().join("pluplu-sanitized");
    let clang = std::env::var_os("CLANGXX").unwrap_or_else(|| "clang++".into());
    let cases = arena::fixtures(root)?;
    let mut reports = json!({});
    for (tool, compiler, flags) in [
        (
            "ftlc",
            ftlc,
            &["-std=c++23", "-O3", "-fsanitize=undefined", "-DPLU_DEBUG"][..],
        ),
        (
            "clang",
            Path::new(&clang),
            &[
                "-std=c++23",
                "-O1",
                "-gline-tables-only",
                "-fsanitize=address,undefined",
                "-fno-sanitize-recover=all",
                "-fno-omit-frame-pointer",
                "-DPLU_DEBUG",
            ][..],
        ),
    ] {
        let version =
            String::from_utf8(frontend::output(Command::new(compiler).arg("--version"))?)?;
        probe(compiler, flags, tmp.path(), timeout)?;
        frontend::output(
            Command::new(compiler)
                .args(flags)
                .args(project::read(root)?.units)
                .arg("-o")
                .arg(&exe),
        )?;
        let results = arena::check(&cases, &exe, &[arena::Mode::Both], jobs.min(2), timeout)?;
        arena::check_against(dir, &results)?;
        fs::write(
            dir.join(format!("sanitizers-{tool}.json")),
            serde_json::to_vec_pretty(&results)?,
        )?;
        reports[tool] = json!({"cases":cases.len(),"compiler":version.lines().next(),"flags":flags,
            "mode":"both","detected_overflow":true});
    }
    ensure!(
        arena::fixtures(root)?.len() == cases.len(),
        "changed fixtures"
    );
    Ok(reports)
}
