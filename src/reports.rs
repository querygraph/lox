//! Portable verdicts are reports for review, never proof evidence.
use crate::{Action, Options, Reported};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

fn version(v: &Value) -> Result<&str> {
    let s = v.as_str().context("expected a verdict")?;
    ensure!(
        matches!(s, "proved" | "partial" | "open" | "refuted" | "unknown"),
        "unknown verdict {s}"
    );
    Ok(s)
}

fn required(v: &Value) -> Result<&str> {
    v.as_str()
        .filter(|s| !s.trim().is_empty())
        .context("required text missing")
}
fn entries(v: &Value) -> Result<&Vec<Value>> {
    v.as_array().context("expected an array")
}

fn validate(data: &Value) -> Result<BTreeMap<(&str, &str), &Value>> {
    ensure!(data["format"] == "verdicts-1", "expected verdicts-1");
    required(&data["tool"])?;
    let mut map = BTreeMap::new();
    for row in entries(&data["functions"])? {
        let file = required(&row["file"])?;
        ensure!(
            !file.contains('\\')
                && !file.contains(':')
                && file.split('/').all(|s| !matches!(s, "." | ".." | "")),
            "invalid report path"
        );
        let name = required(&row["function"])?;
        let status = version(&row["verdict"])?;
        ensure!(row["line"].as_u64().is_some_and(|n| n > 0), "invalid line");
        for condition in entries(&row["given"])? {
            required(condition)?;
        }
        for claim in entries(&row["asked"])? {
            required(&claim["text"])?;
            let answer = version(&claim["verdict"])?;
            ensure!(
                status != "proved" || answer == "proved",
                "incomplete claim in a proved function"
            );
        }
        let why = entries(&row["why"])?;
        ensure!(
            why.is_empty() == (status == "proved"),
            "missing or unexpected reason"
        );
        for reason in why {
            required(&reason["cause"])?;
            required(&reason["message"])?;
        }
        ensure!(
            map.insert((file, name), row).is_none(),
            "duplicate verdict {file} {name}"
        );
    }
    Ok(map)
}

fn read(file: &Path) -> Result<Value> {
    let mut r: Value = serde_json::from_slice(&fs::read(file)?)?;
    if r["format"] != "verdicts-1" && r["verdicts"].is_object() {
        r = r["verdicts"].take();
    }
    validate(&r)?;
    Ok(r)
}

pub fn work(data: &Value) -> Result<Value> {
    let rows = validate(data)?;
    let mut counts = BTreeMap::new();
    let mut jobs = vec![];
    for r in rows.values() {
        *counts.entry(version(&r["verdict"])?).or_insert(0usize) += 1;
        if r["verdict"] != "proved" {
            jobs.push(r);
        }
    }
    Ok(json!({"format":"lux-work-1","tool":data["tool"],"counts":counts,"jobs":jobs,"proof":false}))
}

fn compare(a: &Value, b: &Value) -> Result<Value> {
    ensure!(
        a["tool"] == b["tool"] && a["unit"] == b["unit"],
        "different tools or units"
    );
    let before = validate(a)?;
    let after = validate(b)?;
    let all = before
        .keys()
        .chain(after.keys())
        .copied()
        .collect::<BTreeSet<_>>();
    let mut changes = vec![];
    let mut losses = 0;
    for key in all {
        let x = before.get(&key).copied().unwrap_or(&Value::Null);
        let y = after.get(&key).copied().unwrap_or(&Value::Null);
        if x["verdict"] == y["verdict"] && x["given"] == y["given"] && x["asked"] == y["asked"] {
            continue;
        }
        let lost = x["verdict"] == "proved"
            && (y["verdict"] != "proved" || x["given"] != y["given"])
            || x["asked"].as_array().is_some_and(|claims| {
                claims.iter().any(|c| {
                    c["verdict"] == "proved"
                        && (x["given"] != y["given"]
                            || !y["asked"].as_array().is_some_and(|cs| cs.contains(c)))
                })
            });
        losses += usize::from(lost);
        changes.push(json!({"file":key.0,"function":key.1,"before":x,"after":y,"lost":lost}));
    }
    Ok(
        json!({"format":"lux-compare-1","proof":false,"tool":a["tool"],"losses":losses,"changes":changes}),
    )
}

pub fn run(opt: &Options) -> Result<()> {
    if opt.action == Action::Status {
        let replay = serde_json::from_slice(&fs::read(&opt.input)?)?;
        let history = serde_json::from_slice(&fs::read(
            opt.saved
                .as_ref()
                .context("status expects RECEIPT HISTORY")?,
        )?)?;
        let report =
            crate::status::status(&replay, &history, opt.since).map_err(anyhow::Error::msg)?;
        println!("{}", serde_json::to_string_pretty(&report)?);
        if report["status"] != "proved" {
            return Err(Reported(1).into());
        }
        return Ok(());
    }
    let first = read(&opt.input)?;
    let report = if opt.action == Action::Compare {
        compare(
            &first,
            &read(
                opt.saved
                    .as_ref()
                    .context("compare expects BASELINE CANDIDATE")?,
            )?,
        )?
    } else {
        ensure!(opt.saved.is_none(), "work expects one report");
        work(&first)?
    };
    println!("{}", serde_json::to_string_pretty(&report)?);
    if report["losses"].as_u64().unwrap_or(0) > 0 {
        return Err(Reported(1).into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn changed_assumptions_lose_a_proof() {
        let a = json!({"format":"verdicts-1","tool":"box","functions":[{"file":"x.blood","line":5,"function":"f","verdict":"partial","given":[],"asked":[{"text":"bounds","verdict":"proved"}],"why":[{"cause":"site only","message":"No result rule"}]}]});
        let mut b = a.clone();
        b["functions"][0]["given"] = json!(["x < 3"]);
        assert_eq!(compare(&a, &b).unwrap()["losses"], 1);
        assert_eq!(work(&b).unwrap()["jobs"][0]["file"], "x.blood");
        b["functions"][0]["file"] = json!("../x.blood");
        assert!(work(&b).is_err());
    }
}
