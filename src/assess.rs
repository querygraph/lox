//! A separate verdict for every requested definition. The editor checks
//! source identity again before displaying any of these results.
use crate::{
    Action, Options, compiler, digest, frontend,
    outline::{self, Item},
    pluplu, proof,
    rules::{self, Rule},
    unit,
};
use anyhow::{Context, Result, bail, ensure};
use clang::Clang;
use lox::{evaluate, ir::Function, reverse};
use serde_json::{Value, json};
use std::{collections::BTreeMap, fs, path::Path, process::Command};

struct Target {
    code: Function,
    params: Vec<String>,
}

fn targets(clang: &Clang, path: &Path, text: &str, items: &[Item]) -> Result<Vec<Result<Target>>> {
    frontend::parse(clang, text, |root, _| {
        let candidates = outline::functions(root)
            .into_iter()
            .filter_map(|c| {
                let (file, line, _) = c.get_location()?.get_presumed_location();
                (Path::new(&file) == path).then(|| (line, crate::cpp::name(c), c))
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
                let code = frontend::function(*f)?;
                let params = f
                    .get_arguments()
                    .context("missing formal arguments")?
                    .iter()
                    .map(|p| p.get_name().unwrap_or_default())
                    .collect();
                Ok(Target { code, params })
            })
            .collect())
    })
}

fn result(item: &Item, verdict: &str, reason: &str) -> Value {
    json!({"id":item.id,"line":item.line,"signature":item.signature,"verdict":verdict,"message":reason,"given":[],"asked":[]})
}

struct Assessment<'a> {
    clang: &'a Clang,
    filename: &'a str,
    spec: Option<String>,
    proof: Option<String>,
    timeout: u64,
}

impl Assessment<'_> {
    fn judge(&self, item: &Item, mut target: Target, dir: &Path) -> Result<Value> {
        let mut authored = self.proof.clone();
        let f = &mut target.code;
        let mut promise = item.rules.clone();
        let role = pluplu::export(self.filename, &item.id);
        let rule = if !promise.is_empty() {
            ensure!(
                self.spec.is_none(),
                "both inline and companion contracts present"
            );
            f.name = "subject".into();
            rules::inline(self.clang, f, &target.params, &promise)?
        } else {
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
                guard: None,
                post: false,
                expected: contract.body,
                actual: f.body.clone(),
            }
        };
        let contract = json!({"rules":promise,"signature":item.signature,"inputs":f.inputs,"output":f.body.bits,"spec":rule.spec});
        let rule_hash = digest(serde_json::to_vec(&contract)?);
        let mut report = result(item, "open", "AnTT has not proved the rule");
        report["rule"] =
            json!({"digest":rule_hash,"title":promise.join(" · "),"contract":contract});
        report["given"] = json!(
            promise
                .iter()
                .filter(|s| s.starts_with("requires "))
                .collect::<Vec<_>>()
        );
        report["asked"] = json!(
            promise
                .iter()
                .filter(|s| !s.starts_with("requires "))
                .collect::<Vec<_>>()
        );
        fs::create_dir(dir)?;
        proof::project(
            dir,
            std::slice::from_ref(f),
            Some(&rule.spec),
            authored.as_deref(),
        )?;
        rule.goals(dir, f)?;
        let relative = dir.file_name().unwrap();
        report["project"] = json!(relative.to_str().unwrap());
        report["export"] = json!(f.name);
        if let Some((xs, a, b)) =
            evaluate::witness(&f.inputs, &rule.actual, &rule.expected, rule.guard.as_ref())
        {
            let actual = evaluate::run(&f.body, &xs)
                .context("counterexample escaped the supported fragment")?;
            report["verdict"] = json!("refuted");
            let args = target
                .params
                .iter()
                .zip(xs.iter())
                .map(|(k, x)| format!("{k} = {x}"))
                .collect::<Vec<_>>()
                .join(", ");
            report["message"] = if rule.post {
                json!(format!(
                    "Failed for {args}. Result {actual} violates the rule"
                ))
            } else {
                json!(format!("Failed for {args}. Got {a}, expected {b}"))
            };
            report["example"] = json!({"inputs":xs,"result":actual,"observed":a,"expected":b});
            return Ok(report);
        }
        let claim = format!("lox.checked_{}", f.name);
        match proof::replay(dir, std::slice::from_ref(&claim), self.timeout) {
            Ok(hashes) => {
                report["verdict"] = json!("proved");
                report["message"] = json!("Result rule proved by both AnTT kernels");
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
    let clang = Clang::new().map_err(anyhow::Error::msg)?;
    let ftlc = compiler(opt)?;
    frontend::check_platform(&ftlc)?;
    let version = String::from_utf8(frontend::output(Command::new(&ftlc).arg("--version"))?)?;
    let source = fs::read_to_string(path)?;
    let filename = path
        .file_name()
        .and_then(|x| x.to_str())
        .context("expected UTF-8 filename")?;
    let mut items = outline::list(&clang, path, &source)?;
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
        spec: (spec.exists() || opt.spec.is_some())
            .then(|| fs::read_to_string(&spec))
            .transpose()?,
        proof: (proof.exists() || opt.proof.is_some())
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
    let compiled = frontend::compile(&ftlc, path, &obj, false).and_then(|expanded| {
        let record = unit::read(path, &obj, false)?;
        for (header, hash) in record.headers {
            let name = header
                .strip_prefix(path.parent().unwrap())
                .unwrap_or(&header)
                .to_str()
                .context("header path")?;
            inputs.insert(name.to_string(), hash);
        }
        targets(&clang, path, &expanded, &items)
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
        json!({"format":"lox-assessment-1","source":digest(&source),"file":filename,"ftlc":version.trim(),"compiler":digest(fs::read(ftlc)?),
        "libclang":clang::get_version(),"inputs":inputs,"status":status,"functions":rows,"verdicts":verdicts}),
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
    if opt.action == Action::Verdicts {
        println!("{}", report["verdicts"]);
    } else if opt.json {
        println!("{report}");
    } else {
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
