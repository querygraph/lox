//! Bind a saved assessment to every selected theorem and file. Project
//! paths are computed from row numbers, never read from the saved JSON.
use crate::{artifacts, digest, proof};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{fs, path::Path};

fn kind(row: &Value) -> Result<&'static str> {
    match row["verdict"].as_str() {
        Some("proved") => Ok("evidence"),
        Some("refuted" | "open") if row["witness_evidence"].is_object() => Ok("witness_evidence"),
        _ => bail!("each selected function needs a theorem or a checked witness"),
    }
}

pub(super) fn validate(dir: &Path, report: &Value) -> Result<()> {
    let rows = report["functions"]
        .as_array()
        .context("expected assessment rows")?;
    ensure!(!rows.is_empty(), "empty assessment");
    ensure!(
        dir.is_dir() && !dir.is_symlink() && fs::read_dir(dir)?.count() == rows.len() + 2,
        "unexpected saved assessment inventory"
    );
    for file in ["report.json", "unit.o"] {
        let path = dir.join(file);
        ensure!(
            path.is_file() && !path.is_symlink(),
            "expected a regular {file}"
        );
    }
    ensure!(
        report["unit"]["sha256"] == digest(fs::read(dir.join("unit.o"))?),
        "saved FTLC unit changed"
    );
    for (i, row) in rows.iter().enumerate() {
        let key = kind(row)?;
        let expected = format!("goal-{i}");
        ensure!(row["project"] == expected, "mismatched assessment project");
        let goal = dir.join(&expected);
        let evidence = &row[key];
        ensure!(
            !goal.join("report.json").try_exists()?
                && !goal.join("report.json").is_symlink()
                && evidence["sha256"] == artifacts(&goal)?,
            "saved files changed for {expected}"
        );
        let name = row["export"].as_str().context("expected an export")?;
        let claim = match key {
            "evidence" => format!("lox.checked_{name}"),
            _ => format!("lox.checked_failure_{name}"),
        };
        ensure!(
            evidence["claim"] == claim,
            "unexpected theorem for {expected}"
        );
        let log = fs::read_to_string(goal.join("kernels.log"))?;
        let tools = proof::evidence(&log, &[claim])?;
        ensure!(
            evidence["tools"] == json!(tools),
            "saved AnTT tools changed for {expected}"
        );
    }
    Ok(())
}

pub(super) fn compare(dir: &Path, report: &Value, mut fresh: Value) -> Result<()> {
    let reread: Value = serde_json::from_slice(&fs::read(dir.join("report.json"))?)?;
    ensure!(*report == reread, "report changed during verification");
    validate(dir, report)?;
    let rows = report["functions"]
        .as_array()
        .context("expected assessment rows")?;
    ensure!(
        fresh["functions"]
            .as_array()
            .is_some_and(|current| current.len() == rows.len()),
        "selected functions have changed"
    );
    // Kernel scheduling and elapsed time can change the transcript. Both
    // transcripts have passed the exact claim and trust checks above or
    // in proof::replay. All other bytes and tool identities must agree.
    for (i, row) in rows.iter().enumerate() {
        let key = kind(row)?;
        let value = &mut fresh["functions"][i][key]["sha256"]["kernels.log"];
        ensure!(value.is_string(), "missing fresh {key} for goal-{i}");
        *value = row[key]["sha256"]["kernels.log"].clone();
    }
    ensure!(
        *report == fresh,
        "saved assessment differs from the fresh check"
    );
    Ok(())
}
