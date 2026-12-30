//! A separate verdict for every requested definition. The editor checks
//! source identity again before displaying any of these results.
mod replay;

use crate::{
    Action, Options, compiler, digest, frontend,
    outline::{self, Item},
    pluplu, proof,
    rules::{self, Kind, Rule},
    unit,
};
use anyhow::{Context, Result, bail, ensure};
use lox::{evaluate, ir::Expr, reverse};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
    process::Command,
};

fn decimal(value: u64, bits: u8, signed: bool) -> String {
    if signed && (value >> (bits - 1)) != 0 {
        return (i128::from(value) - (1i128 << bits)).to_string();
    }
    value.to_string()
}

fn arguments(inputs: &[frontend::Input], xs: &[u64]) -> String {
    if inputs.is_empty() {
        return "the call with no arguments".into();
    }
    inputs
        .iter()
        .zip(xs)
        .map(|(i, v)| format!("{} = {}", i.path, decimal(*v, i.bits, i.signed)))
        .collect::<Vec<_>>()
        .join(", ")
}

pub(super) struct Target {
    concurrency: Option<Value>,
    pub translation: frontend::Translation,
}

pub(super) fn targets(
    clang: &frontend::Reader,
    path: &Path,
    text: &str,
    items: &[Item],
    inventory: bool,
    macros: &BTreeSet<String>,
) -> Result<Vec<Result<Target>>> {
    clang.parse(text, |root, _| {
        let candidates = outline::functions(root)
            .into_iter()
            .filter_map(|c| {
                let (file, line, _) = c.get_location()?.get_presumed_location();
                (Path::new(&file) == path).then(|| (line, outline::identifier(c), c))
            })
            .collect::<Vec<_>>();
        Ok(items
            .iter()
            .map(|item| {
                let mut matches = candidates.iter().filter(|(line, name, _)| {
                    *line == item.line
                        && (*name == item.id
                            || item
                                .id
                                .strip_prefix(name)
                                .is_some_and(|s| s.starts_with(' ') || s.starts_with('@')))
                });
                let (_, _, f) = matches
                    .next()
                    .context("no matching definition in the active FTLC configuration")?;
                ensure!(
                    matches.next().is_none(),
                    "ambiguous definition on line {}",
                    item.line
                );
                rules::names(root, *f, &item.rules, macros)?;
                let concurrent = item
                    .rules
                    .iter()
                    .filter_map(|s| s.strip_prefix("concurrent "))
                    .collect::<Vec<_>>();
                let (t, concurrency) = match concurrent.as_slice() {
                    [] => (
                        frontend::for_rules(clang, *f, &item.rules, inventory)?,
                        None,
                    ),
                    [peer] => {
                        ensure!(
                            item.rules.iter().all(|s| s.starts_with("concurrent ")
                                || s.starts_with("returns ")
                                || s.starts_with("ensures ")
                                || s == "safe"),
                            "concurrency claims cover all admitted executions"
                        );
                        let (t, report) = crate::concurrent::translate(root, *f, peer)?;
                        (t, Some(report))
                    }
                    _ => bail!("expected a single concurrent partner"),
                };
                Ok(Target {
                    concurrency,
                    translation: t,
                })
            })
            .collect())
    })
}

fn result(item: &Item, verdict: &str, reason: &str) -> Value {
    json!({"id":item.id,"line":item.line,"signature":item.signature,"verdict":verdict,"message":reason,"given":[],"asked":[]})
}

struct Assessment<'a> {
    clang: &'a frontend::Reader,
    filename: &'a str,
    spec: Option<String>,
    proof: Option<String>,
    timeout: u64,
}

impl Assessment<'_> {
    fn judge(&self, item: &Item, selected: Target, dir: &Path) -> Result<Value> {
        let Target {
            concurrency,
            translation: mut target,
        } = selected;
        let params = target.inputs.iter().map(|p| &p.path).collect::<Vec<_>>();
        let mut authored = self.proof.clone();
        let mut promise = item.rules.clone();
        let role = pluplu::export(self.filename, &item.id);
        let rule = if !promise.is_empty() {
            ensure!(
                self.spec.is_none(),
                "both inline and companion contracts present"
            );
            target.code.name = if promise.iter().any(|s| s == "safe") {
                "subject_safety"
            } else {
                "subject"
            }
            .into();
            ensure!(
                authored.is_none(),
                "cannot combine an authored proof with inline rules"
            );
            rules::inline(self.clang, &target, &promise)?
        } else {
            ensure!(
                target.updates.is_empty(),
                "receiver writes require an inline ensures or safe contract"
            );
            let f = &mut target.code;
            ensure!(
                target.obligations.is_empty(),
                "conditional safety requires an inline contract"
            );
            let text = if let Some(spec) = &self.spec {
                spec.clone()
            } else if let Some(name) = role {
                f.name = name.to_string();
                authored = pluplu::selected_proof(name);
                pluplu::SPEC.to_string()
            } else {
                return Ok(result(item, "open", "Pure word body, no result contract"));
            };
            let defs = reverse::declarations(&text).map_err(anyhow::Error::msg)?;
            let Some(contract) = defs.into_iter().find(|g| g.name == f.name) else {
                return Ok(result(item, "open", "No contract for this definition"));
            };
            ensure!(
                f.inputs == contract.inputs && f.body.bits == contract.body.bits,
                "contract has a different signature"
            );
            promise.push(format!("equals Spec.{} on every input", f.name));
            Rule {
                spec: text,
                definitions: Vec::new(),
                outputs: Vec::new(),
                safety: Vec::new(),
                guard: None,
                kind: Kind::Equality,
                expected: contract.body,
                actual: f.body.clone(),
            }
        };
        let f = &target.code;
        let state = !target.updates.is_empty();
        let safety_only = rule.kind == Kind::Safety;
        let output = (!target.output_void).then_some(f.body.bits);
        let mut contract = json!({"rules":promise,"signature":item.signature,"parameters":params,"domain":target.domain,"inputs":f.inputs,"types":target.inputs,"output":output,"output_signed":target.output_signed,"spec":rule.spec});
        if state {
            contract["writes"] = json!(
                target
                    .updates
                    .iter()
                    .map(|(i, _)| &target.inputs[*i].path)
                    .collect::<Vec<_>>()
            );
        }
        let rule_hash = digest(serde_json::to_vec(&contract)?);
        let mut report = result(item, "open", "AnTT has not proved the rule");
        report["scope"] = json!(if safety_only {
            "safety"
        } else if state {
            "state_and_safety"
        } else {
            "result_and_safety"
        });
        if !target.instances.is_empty() {
            report["instances"] = json!(target.instances);
        }
        report["rule"] =
            json!({"digest":rule_hash,"title":promise.join(" · "),"contract":contract});
        report["given"] = json!(
            promise
                .iter()
                .filter(|s| s.starts_with("requires "))
                .chain(&target.domain)
                .collect::<Vec<_>>()
        );
        report["asked"] = json!(
            promise
                .iter()
                .filter(|s| !s.starts_with("requires ") && s.as_str() != "safe")
                .collect::<Vec<_>>()
        );
        let relative = dir.file_name().unwrap();
        report["project"] = json!(relative.to_str().unwrap());
        report["export"] = json!(f.name);
        let checks = &mut target.obligations;
        let induction = target.exit.is_some() && concurrency.is_none();
        if let Some(concurrency) = &concurrency {
            report["concurrency"] = concurrency.clone();
        }
        let exit = target.exit.clone().unwrap_or_else(|| Expr::lit(1, 1));
        let result_guard = rule
            .guard
            .clone()
            .unwrap_or_else(|| Expr::lit(1, 1))
            .both(exit.clone());
        if induction {
            report["induction"] = json!({"universal":params.iter().filter(|n|n.starts_with("lox_head_")).collect::<Vec<_>>(),"measure":"unsigned strict decrease"});
        }
        for mut c in rule.safety.iter().cloned() {
            c.condition = Expr::branch(exit.clone(), c.condition, Expr::lit(1, 1));
            checks.push(c);
        }
        if safety_only || !checks.is_empty() {
            report["safety"] = json!(checks.iter().map(|o| &o.description).collect::<Vec<_>>());
            report["asked"]
                .as_array_mut()
                .unwrap()
                .push(json!("all evaluated operations are defined"));
        }
        let safe = frontend::Obligation::conjunction(checks);
        let outside = checks.iter().filter(|o| o.outside().is_some()).cloned();
        let outside = outside.collect::<Vec<_>>();
        let search = |x: &Expr, y: &Expr, guard: Option<&Expr>| {
            evaluate::witness(&f.inputs, x, y, guard).map(|(xs, _, _)| xs)
        };
        let valid = Expr::lit(1, 1);
        let mut example = None;
        // A failure within the model says more than an input it leaves out.
        if !outside.is_empty() {
            let within = frontend::Obligation::conjunction(&outside)
                .both(rule.guard.clone().unwrap_or_else(|| valid.clone()));
            example = search(&safe, &valid, Some(&within));
            if example.is_none() && rule.actual != rule.expected {
                let within = within.both(exit.clone());
                example = search(&rule.actual, &rule.expected, Some(&within));
            }
        }
        if example.is_none() && !checks.is_empty() {
            example = search(&safe, &valid, rule.guard.as_ref());
        }
        if example.is_none() && rule.actual != rule.expected {
            example = search(&rule.actual, &rule.expected, Some(&result_guard));
        }
        fs::create_dir(dir)?;
        let reduce = example.is_some()
            || rule.kind != Kind::Equality
            || (!rule.definitions.is_empty()
                && (target.exit.is_some()
                    || !checks.is_empty()
                    || rule.guard.is_some()
                    || rule.actual != rule.expected));
        if reduce {
            // Generate only the requested decision. A closed witness has
            // a different type from an authored universal proof.
            proof::base(dir, Some(&rule.spec))?;
            match crate::decision::reduce(dir, f, &rule, safe, target.exit.as_ref(), example.take())
            {
                Ok(reduction) => {
                    report["decisions"] = json!({"nodes":reduction.nodes,"steps":reduction.steps});
                    example = reduction.counterexample;
                }
                Err(e) => {
                    report["detail"] = json!(format!("{e:#}"));
                    report["message"] = json!("Could not construct the required AnTT proof");
                    return Ok(report);
                }
            }
        } else {
            proof::project(
                dir,
                std::slice::from_ref(f),
                Some(&rule.spec),
                authored.as_deref(),
            )?;
        }
        if let Some(xs) = example {
            if let Some(guard) = &rule.guard {
                ensure!(
                    evaluate::run(guard, &xs) == Some(1),
                    "invalid counterexample outside precondition"
                );
            }
            let claim = format!("lox.checked_failure_{}", f.name);
            match proof::replay(dir, std::slice::from_ref(&claim), self.timeout) {
                Ok(hashes) => {
                    report["witness_evidence"] = json!({"claim":claim,"inputs":xs,"kernels":["new","proved"],"tools":hashes,"sha256":crate::artifacts(dir)?});
                }
                Err(e) => {
                    report["verdict"] = json!("unknown");
                    report["message"] =
                        json!("Could not verify the proposed witness in both AnTT kernels");
                    report["detail"] = json!(format!("{e:#}"));
                    return Ok(report);
                }
            }
            for o in checks {
                if evaluate::run(&o.condition, &xs).context("undefined example condition")? == 0 {
                    let arguments = arguments(&target.inputs, &xs);
                    if induction {
                        report["message"] = json!(format!(
                            "Loop obligation failed for {arguments}. {}",
                            o.description
                        ));
                        report["induction"]["failed"] =
                            json!({"state":xs,"condition":o.description});
                        return Ok(report);
                    }
                    if let Some(why) = o.outside() {
                        report["message"] = json!(format!(
                            "For {arguments}, control reaches code outside of the model: {why}"
                        ));
                        report["bound_example"] = json!({"inputs":xs});
                        return Ok(report);
                    }
                    if o.description == "dynamic sequence read exceeds the observed prefix" {
                        report["message"] = json!(format!(
                            "For {arguments}, a live sequence index is beyond the modeled prefix"
                        ));
                        report["bound_example"] = json!({"inputs":xs});
                        return Ok(report);
                    }
                    if o.description == "loop must exit within the unroll limit" {
                        report["message"] =
                            json!(format!("For {arguments} the loop exceeds the proof bound"));
                        report["bound_example"] = json!({"inputs":xs});
                        return Ok(report);
                    }
                    report["verdict"] = json!("refuted");
                    report["message"] = json!(format!("Failed for {arguments}. {}", o.description));
                    report["example"] = json!({"inputs":xs,"violated":o.description});
                    return Ok(report);
                }
            }
            let a = evaluate::run(&rule.actual, &xs).context("cannot evaluate the result")?;
            let b = evaluate::run(&rule.expected, &xs).context("cannot evaluate the contract")?;
            ensure!(
                a != b && evaluate::run(&exit, &xs) == Some(1),
                "circuit counterexample did not reproduce"
            );
            if induction {
                report["message"] = json!("The invariant does not imply the result at loop exit");
                report["induction"]["failed"] =
                    json!({"state":xs,"condition":"exit implies result"});
                return Ok(report);
            }
            let actual = evaluate::run(&f.body, &xs)
                .context("counterexample escaped the supported fragment")?;
            report["verdict"] = json!("refuted");
            let args = arguments(&target.inputs, &xs);
            report["message"] = if state {
                json!(format!(
                    "Failed for {args}. The final state violates the postcondition"
                ))
            } else if rule.kind == Kind::Postcondition {
                json!(format!(
                    "Failed for {args}. Result {actual} violates the rule"
                ))
            } else {
                json!(format!(
                    "Failed for {args}. Got {}, expected {}",
                    decimal(a, f.body.bits, target.output_signed),
                    decimal(b, f.body.bits, target.output_signed)
                ))
            };
            report["example"] = json!({"inputs":xs,"result":(!target.output_void).then_some(actual),"observed":a,"expected":b});
            if state {
                let mut fields = BTreeMap::new();
                for (slot, field) in &target.updates {
                    fields.insert(
                        &target.inputs[*slot].path,
                        evaluate::run(field, &xs).context("missing final field")?,
                    );
                }
                report["example"]["after"] = json!(fields);
            }
            return Ok(report);
        }
        let claim = format!("lox.checked_{}", f.name);
        match proof::replay(dir, std::slice::from_ref(&claim), self.timeout) {
            Ok(hashes) => {
                report["verdict"] = json!("proved");
                report["message"] = json!(if safety_only {
                    "Safety obligations proved by both AnTT kernels"
                } else if state {
                    "Receiver postcondition and safety proved by both AnTT kernels"
                } else {
                    "Result rule proved by both AnTT kernels"
                });
                report["evidence"] = json!({"claim":claim,"kernels":["new","proved"],"tools":hashes,"sha256":crate::artifacts(dir)?});
            }
            Err(e) if e.is::<proof::Refused>() => {
                report["detail"] = json!(e.to_string());
            }
            Err(e) => {
                report["verdict"] = json!("unknown");
                report["message"] = json!(format!("AnTT unavailable or incomplete: {e:#}"));
            }
        }
        Ok(report)
    }
}

fn approved(opt: &Options, path: &Path, rows: &mut [Value]) -> Result<()> {
    let Some(file) = &opt.approved else {
        return Ok(());
    };
    let file = file.canonicalize()?;
    let data: Value = serde_json::from_slice(&fs::read(&file)?)?;
    ensure!(
        data["format"] == "approved-rules-1" && data["tool"] == "lox",
        "expected Lox approved-rules-1"
    );
    let mut approved = BTreeMap::new();
    for row in data["rules"].as_array().context("missing rules")? {
        let name = row["file"].as_str().context("rule file")?;
        ensure!(
            Path::new(name)
                .components()
                .all(|c| matches!(c, std::path::Component::Normal(_))),
            "invalid approved file"
        );
        if file.parent().unwrap().join(name) != path {
            continue;
        }
        let id = row["function"].as_str().context("function name")?;
        let digest = row["digest"].as_str().context("rule digest")?;
        ensure!(
            approved.insert(id, digest).is_none(),
            "duplicate approval of {id}"
        );
    }
    for row in rows {
        let key = row["id"].as_str().unwrap();
        if let Some(d) = approved.remove(key) {
            row["approval"] = json!(if row["rule"]["digest"] == d {
                "approved"
            } else if row.get("rule").is_none() {
                "removed"
            } else {
                "changed"
            });
        } else if opt.require_reviewed {
            row["approval"] = json!("missing");
        }
    }
    ensure!(
        !opt.only.is_empty() || approved.is_empty(),
        "approved function removed: {:?}",
        approved.keys()
    );
    Ok(())
}

pub fn portable(file: &str, rows: &[Value]) -> Value {
    let functions=rows.iter().map(|r|{
        let why=if r["verdict"]=="proved"{vec![]}else{vec![json!({"cause":if r["verdict"]=="refuted"{"counterexample"}else if r["verdict"]=="open"{"needs a proof"}else{"unsupported or incomplete"},"message":r["message"],"file":file,"line":r["line"]})]};
        let asked=r["asked"].as_array().unwrap().iter().map(|x|json!({"text":x,"verdict":r["verdict"]})).collect::<Vec<_>>();
        json!({"file":file,"function":r["id"],"line":r["line"],"verdict":r["verdict"],"given":r["given"],"asked":asked,"why":why})
    }).collect::<Vec<_>>();
    json!({"format":"verdicts-1","tool":"lox","functions":functions})
}

fn check(opt: &Options, path: &Path, dir: &Path) -> Result<Value> {
    let ftlc = compiler(opt)?;
    let clang = frontend::Reader::new(&ftlc)?;
    let version = String::from_utf8(frontend::output(Command::new(&ftlc).arg("--version"))?)?;
    let source = fs::read_to_string(path)?;
    let filename = path
        .file_name()
        .and_then(|x| x.to_str())
        .context("expected UTF-8 filename")?;
    let mut items = outline::list(&clang.clang, path, &source)?;
    if !opt.only.is_empty() {
        for name in &opt.only {
            ensure!(
                items.iter().any(|i| i.id == *name),
                "no definition named {name}"
            );
        }
        items.retain(|i| opt.only.contains(&i.id));
    }
    ensure!(
        !items.is_empty(),
        "no C++ definitions in {}",
        path.display()
    );
    if opt.safety_only {
        for item in &mut items {
            item.rules.retain(|s| {
                !s.starts_with("returns ") && !s.starts_with("ensures ") && s != "safe"
            });
            item.rules.push("safe".into());
        }
    }
    let obj = dir.join("unit.o");
    let spec = opt
        .spec
        .clone()
        .unwrap_or_else(|| path.with_extension("antt"));
    let proof = opt
        .proof
        .clone()
        .unwrap_or_else(|| path.with_extension("proof.antt"));
    let contract = Assessment {
        clang: &clang,
        filename,
        spec: (!opt.safety_only && (spec.try_exists()? || opt.spec.is_some()))
            .then(|| fs::read_to_string(&spec))
            .transpose()?,
        proof: (!opt.safety_only && (proof.try_exists()? || opt.proof.is_some()))
            .then(|| fs::read_to_string(&proof))
            .transpose()?,
        timeout: opt.timeout,
    };
    let mut inputs = BTreeMap::from([(filename.to_owned(), digest(&source))]);
    if let Some(s) = &contract.spec {
        inputs.insert(
            spec.file_name().unwrap().to_string_lossy().to_string(),
            digest(s),
        );
    }
    if let Some(s) = &contract.proof {
        inputs.insert(
            proof.file_name().unwrap().to_string_lossy().to_string(),
            digest(s),
        );
    }
    let mut unit = Value::Null;
    let mut headers = BTreeMap::new();
    let compiled = frontend::compile(&ftlc, path, &obj, false).and_then(|expanded| {
        let record = unit::read(path, &obj, false)?;
        unit = json!({"sha256":digest(fs::read(&obj)?),"target":record.target,
            "preprocessed_sha256":digest(&expanded)});
        headers = record.headers.clone();
        for (header, hash) in &record.headers {
            let name = header
                .strip_prefix(path.parent().unwrap())
                .unwrap_or(header)
                .to_str()
                .context("header path")?;
            ensure!(
                inputs.insert(name.to_string(), hash.clone()).is_none(),
                "ambiguous input {name}"
            );
        }
        // Without contracts there is no name to misread.
        let macros = if items.iter().any(|i| !i.rules.is_empty()) {
            let mut files = vec![source.clone()];
            for header in record.headers.keys() {
                files.push(String::from_utf8_lossy(&fs::read(header)?).into_owned());
            }
            rules::macros(&frontend::macros(&ftlc, path)?, &files)?
        } else {
            BTreeSet::new()
        };
        targets(&clang, path, &expanded, &items, false, &macros)
    });
    let mut rows = Vec::new();
    match compiled {
        Ok(choices) => {
            for (i, (item, choice)) in items.iter().zip(choices).enumerate() {
                let out = dir.join(format!("goal-{i}"));
                rows.push(
                    choice
                        .and_then(|t| contract.judge(item, t, &out))
                        .unwrap_or_else(|e| result(item, "unknown", &format!("{e:#}"))),
                );
            }
        }
        Err(e) => {
            for item in &items {
                rows.push(result(
                    item,
                    "unknown",
                    &format!("Compilation failed: {e:#}"),
                ));
            }
        }
    }
    ensure!(
        fs::read(path)? == source.as_bytes(),
        "source changed during assessment"
    );
    for (header, hash) in &headers {
        ensure!(
            digest(fs::read(header)?) == *hash,
            "header changed during assessment: {}",
            header.display()
        );
    }
    for (file, initial) in [(&spec, &contract.spec), (&proof, &contract.proof)] {
        ensure!(
            match initial {
                Some(text) => fs::read_to_string(file)? == *text,
                None => opt.safety_only || !file.try_exists()?,
            },
            "companion changed during assessment: {}",
            file.display()
        );
    }
    approved(opt, path, &mut rows)?;
    let status = if rows.iter().any(|r| {
        r["verdict"] == "refuted"
            || r["verdict"] == "open"
            || r.get("approval").is_some_and(|v| v != "approved")
    }) {
        "refused"
    } else if rows.iter().any(|r| r["verdict"] != "proved") {
        "inconclusive"
    } else {
        "checked"
    };
    let verdicts = portable(filename, &rows);
    Ok(
        json!({"format":"lox-assessment-1","lox":producer(),"source":digest(&source),"file":filename,"ftlc":version.trim(),"compiler":digest(fs::read(ftlc)?),
        "libclang":clang::get_version(),"inputs":inputs,"unit":unit,"status":status,"functions":rows,"verdicts":verdicts}),
    )
}

pub fn run(opt: &Options) -> Result<()> {
    ensure!(
        opt.saved.is_none() && !opt.stdin && !opt.suite && opt.export.is_empty(),
        "unsupported arguments for an assessment"
    );
    let tmp = tempfile::tempdir()?;
    let path = if opt.action == Action::Doctor {
        ensure!(
            opt.spec.is_none() && opt.proof.is_none() && opt.only.is_empty(),
            "doctor uses a built-in test"
        );
        let path = tmp.path().join("probe.cpp");
        fs::write(
            &path,
            "//@ returns x & 15u\nunsigned tag(unsigned x) { return x & 15u; }\n",
        )?;
        path.canonicalize()?
    } else {
        opt.input.canonicalize()?
    };
    let dir = opt
        .out
        .clone()
        .unwrap_or_else(|| tmp.path().join("evidence"));
    ensure!(!dir.exists(), "output already exists: {}", dir.display());
    fs::create_dir_all(&dir)?;
    let report = check(opt, &path, &dir)?;
    fs::write(dir.join("report.json"), serde_json::to_vec_pretty(&report)?)?;
    print_report(opt, &path, &report)
}

/// Rebuild from the user's source and options. Never execute a path or
/// compile a project taken from the saved report.
/// Which Lox made a report. A later version can find that an earlier one read
/// a contract wrongly.
fn producer() -> Value {
    json!({"version":env!("CARGO_PKG_VERSION"),"commit":option_env!("LOX_COMMIT")})
}

/// Can this Lox repeat an assessment of that one, and are both known to be the
/// same program? Builds without a commit can differ, also from each other.
fn same_producer(saved: &Value, current: &Value) -> Result<bool> {
    let known = saved["commit"].is_string() && current["commit"].is_string();
    ensure!(
        saved["version"].is_string()
            && saved["version"] == current["version"]
            && (!known || saved["commit"] == current["commit"]),
        "another version of Lox made this assessment, repeat it"
    );
    Ok(known)
}

pub fn verify(opt: &Options, dir: &Path, mut saved: Value) -> Result<()> {
    ensure!(
        !opt.stdin && !opt.suite && opt.export.is_empty(),
        "unsupported arguments for a saved assessment"
    );
    let known = same_producer(&saved["lox"], &producer())?;
    replay::validate(dir, &saved)?;
    let path = opt.input.canonicalize()?;
    ensure!(
        saved["source"] == digest(fs::read(&path)?),
        "source changed since assessment"
    );
    let temp = tempfile::tempdir()?;
    let mut fresh = check(opt, &path, temp.path())?;
    // Compared above, where an unknown commit equals nothing.
    fresh["lox"] = saved["lox"].clone();
    replay::compare(dir, &saved, fresh)?;
    saved["verified"] = json!(dir);
    saved["commit_known"] = json!(known);
    print_report(opt, &path, &saved)
}

fn print_report(opt: &Options, path: &Path, report: &Value) -> Result<()> {
    if opt.action == Action::Verdicts {
        println!("{}", report["verdicts"]);
    } else if opt.json {
        println!("{report}");
    } else {
        if let Some(dir) = report["verified"].as_str() {
            let known = report["commit_known"] == true;
            let note = if known { "" } else { ", commit unknown" };
            println!("Reproduced every assessment in {dir}{note}");
        }
        for r in report["functions"].as_array().unwrap() {
            println!(
                "{}:{}  {}  {}  {}",
                path.display(),
                r["line"],
                r["id"].as_str().unwrap(),
                r["verdict"].as_str().unwrap(),
                r["message"].as_str().unwrap()
            );
        }
    }
    if report["status"] != "checked" {
        bail!(crate::Reported(if report["status"] == "refused" {
            1
        } else {
            2
        }));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_unknown_commit_equals_nothing() {
        let lox = |version: &str, commit: Option<&str>| json!({"version":version,"commit":commit});
        let ask = |a: &Value, b: &Value| same_producer(a, b).ok();
        let (a, b) = (lox("0.1.1", Some("a")), lox("0.1.1", Some("b")));
        let none = lox("0.1.1", None);
        assert_eq!(ask(&a, &a), Some(true));
        assert_eq!(ask(&a, &b), None);
        for (x, y) in [(&none, &none), (&a, &none), (&none, &a)] {
            assert_eq!(ask(x, y), Some(false));
        }
        assert_eq!(ask(&lox("0.1.0", Some("a")), &a), None);
        assert_eq!(ask(&lox("0.1.0", None), &none), None);
        // Reports before 0.1.1 do not say who made them.
        assert_eq!(ask(&Value::Null, &none), None);
        assert_eq!(ask(&Value::Null, &Value::Null), None);
    }
}
