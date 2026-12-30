//! Translation inventory only. No contract is discharged here and the
//! result cannot be consumed as a verdicts-1 report.
use crate::{Options, assess, compiler, cpp, digest, frontend, outline, pluplu, project, unit};
use anyhow::{Context, Result, ensure};
use serde::Serialize;
use serde_json::json;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    process::Command,
};

#[derive(Clone, Copy, Serialize, PartialEq, Eq, PartialOrd, Ord)]
#[serde(rename_all = "snake_case")]
enum Model {
    Word,
    Conditional,
    /// Other inputs reach code outside of the fragment.
    SomeInputs,
    Safety,
    State,
    Unsupported,
}

#[derive(Clone, Serialize)]
pub struct Analysis {
    model: Model,
    pub word_error: Option<String>,
    obligations: BTreeSet<String>,
    /// Why the model leaves some inputs out.
    #[serde(skip)]
    outside: BTreeSet<String>,
    assumptions: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    writes: Vec<String>,
}

impl Analysis {
    pub fn new(t: Result<frontend::Translation>) -> Self {
        let t = match t {
            Err(e) => {
                return Self {
                    model: Model::Unsupported,
                    word_error: Some(format!("{e:#}")),
                    obligations: BTreeSet::new(),
                    outside: BTreeSet::new(),
                    assumptions: vec![],
                    writes: vec![],
                };
            }
            Ok(t) => t,
        };
        let writes = t
            .updates
            .iter()
            .map(|(i, _)| t.inputs[*i].path.clone())
            .collect::<Vec<_>>();
        let outside = t.obligations.iter().filter_map(|o| o.outside());
        let outside = outside.map(str::to_owned).collect::<BTreeSet<_>>();
        let model = if !outside.is_empty() {
            Model::SomeInputs
        } else if !writes.is_empty() {
            Model::State
        } else if t.output_void {
            Model::Safety
        } else if t.exit.is_some() || !t.obligations.is_empty() {
            Model::Conditional
        } else {
            Model::Word
        };
        let obligations = t
            .obligations
            .iter()
            .map(|o| o.description.clone())
            .collect();
        let assumptions = t.domain.clone();
        let word_error = if !writes.is_empty() {
            Some("receiver writes, use an inline postcondition or assess --safety-only".into())
        } else if t.output_void {
            Some("void function, use assess --safety-only".into())
        } else {
            t.into_total().err().map(|e| format!("{e:#}"))
        };
        Self {
            model,
            word_error,
            obligations,
            outside,
            assumptions,
            writes,
        }
    }
}

#[derive(Serialize)]
struct Row {
    file: PathBuf,
    line: u32,
    function: String,
    signature: String,
    source_sha256: String,
    instances: BTreeSet<String>,
    profile_export: Option<&'static str>,
    #[serde(flatten)]
    analysis: Analysis,
}

fn selection(opt: &Options, name: &str) -> bool {
    opt.only.is_empty() || opt.only.iter().any(|n| n == name)
}

fn file_rows(
    opt: &Options,
    path: &Path,
    clang: &frontend::Reader,
    source: &str,
    expanded: &str,
) -> Result<Vec<Row>> {
    let name = path
        .file_name()
        .and_then(|n| n.to_str())
        .context("expected a UTF-8 filename")?;
    let mut items = outline::list(&clang.clang, path, source)?;
    items.retain(|i| selection(opt, &i.id));
    let targets = assess::targets(clang, path, expanded, &items, true, &Default::default())?;
    items
        .into_iter()
        .zip(targets)
        .map(|(item, target)| {
            let [lo, hi] = item.bytes;
            let body = source.get(lo..hi).context("invalid definition range")?;
            Ok(Row {
                file: name.into(),
                line: item.line,
                profile_export: pluplu::export(name, &item.id),
                function: item.id,
                signature: item.signature,
                source_sha256: digest(body),
                instances: BTreeSet::from([name.to_owned()]),
                analysis: Analysis::new(target.map(|t| t.translation)),
            })
        })
        .collect()
}

pub fn run(opt: &Options) -> Result<()> {
    ensure!(
        opt.saved.is_none()
            && opt.spec.is_none()
            && opt.proof.is_none()
            && opt.approved.is_none()
            && !opt.stdin
            && !opt.suite
            && opt.export.is_empty()
            && opt.project_root.is_none(),
        "expected coverage FILE_OR_PLUPLU [--only NAME] [--out DIR] [--json]"
    );
    if let Some(out) = &opt.out {
        ensure!(!out.try_exists()?, "output already exists");
    }
    let source = opt.input.canonicalize()?;
    let ftlc = compiler(opt)?;
    let clang = frontend::Reader::new(&ftlc)?;
    let version = String::from_utf8(frontend::output(Command::new(&ftlc).arg("--version"))?)?;
    let temp = tempfile::tempdir()?;
    let mut coverage = cpp::Coverage::default();
    let mut rows = Vec::new();
    let mut units = vec![];
    let project = source
        .is_dir()
        .then(|| project::read(&source))
        .transpose()?;
    let paths = project
        .as_ref()
        .map_or_else(|| std::slice::from_ref(&source), |p| p.units.as_slice());
    let mut inputs = BTreeMap::new();
    for path in paths {
        let object = temp.path().join("unit.o");
        let raw = fs::read_to_string(path)?;
        let expanded = frontend::compile(&ftlc, path, &object, false)?;
        let unit = unit::read(path, &object, false)?;
        ensure!(
            digest(&raw) == unit.source_sha256,
            "source changed during coverage"
        );
        inputs.insert(path.clone(), unit.source_sha256);
        for (header, hash) in unit.headers {
            if let Some(previous) = inputs.insert(header, hash.clone()) {
                ensure!(previous == hash, "inconsistent header inputs");
            }
        }
        units.push(
            json!({"file":path,"target":unit.target,"preprocessed_sha256":digest(&expanded)}),
        );
        if project.is_some() {
            clang.parse(&expanded, |root, text| {
                coverage.inspect(root, text, path, None)
            })?;
        } else {
            rows = file_rows(opt, path, &clang, &raw, &expanded)?;
        }
    }
    if let Some(project) = project {
        ensure!(
            project == project::read(&source)?,
            "project changed during coverage"
        );
        for d in coverage
            .definitions
            .into_values()
            .filter(|d| selection(opt, &d.name))
        {
            let profile_export = d
                .file
                .file_name()
                .and_then(|f| f.to_str())
                .and_then(|file| pluplu::export(file, &d.name));
            rows.push(Row {
                file: d.file.strip_prefix(&source).unwrap_or(&d.file).to_owned(),
                line: d.line,
                function: d.name,
                signature: d.signature,
                source_sha256: d.body_sha256,
                instances: d.instances,
                profile_export,
                analysis: d.analysis,
            });
        }
    }
    for name in &opt.only {
        ensure!(
            rows.iter().any(|r| r.function == *name),
            "no definition named {name}"
        );
    }
    for (file, hash) in &inputs {
        ensure!(
            digest(fs::read(file)?) == *hash,
            "input changed during coverage: {}",
            file.display()
        );
    }
    rows.sort_by(|a, b| (&a.file, a.line, &a.function).cmp(&(&b.file, b.line, &b.function)));
    let mut counts = BTreeMap::from([
        (Model::Word, 0),
        (Model::Conditional, 0),
        (Model::Safety, 0),
        (Model::State, 0),
        (Model::SomeInputs, 0),
        (Model::Unsupported, 0),
    ]);
    let mut reasons = BTreeMap::new();
    for row in &rows {
        *counts.entry(row.analysis.model).or_default() += 1usize;
        let whole = row.analysis.word_error.as_ref();
        let whole = whole.filter(|_| row.analysis.model == Model::Unsupported);
        for why in row.analysis.outside.iter().chain(whole) {
            *reasons.entry(why).or_insert(0usize) += 1;
        }
    }
    let report = json!({"format":"lox-coverage-1","proof":false,"input":source,
        "compiler":digest(fs::read(ftlc)?),"ftlc":version.trim(),"libclang":clang::get_version(),
        "flags":frontend::FLAGS,"inputs":inputs,"units":units,"definitions":rows.len(),
        "counts":counts,"unsupported_reasons":reasons,"rows":rows});
    if let Some(out) = &opt.out {
        if let Some(p) = out.parent() {
            fs::create_dir_all(p)?;
        }
        fs::create_dir(out)?;
        fs::write(
            out.join("coverage.json"),
            serde_json::to_vec_pretty(&report)?,
        )?;
    }
    if opt.json {
        println!("{report}");
    } else {
        println!(
            "{} definitions in {} FTLC units. Translation only, no proofs run.",
            rows.len(),
            units.len()
        );
        println!(
            "{} word models, {} conditional, {} safety only, {} state transitions, {} for some inputs, {} unsupported",
            counts[&Model::Word],
            counts[&Model::Conditional],
            counts[&Model::Safety],
            counts[&Model::State],
            counts[&Model::SomeInputs],
            counts[&Model::Unsupported]
        );
        if !source.is_dir() || !opt.only.is_empty() {
            for row in rows {
                println!(
                    "{}:{}  {}  {}",
                    row.file.display(),
                    row.line,
                    row.function,
                    row.analysis.word_error.as_deref().unwrap_or("word model")
                );
            }
        } else {
            let mut common = reasons.into_iter().collect::<Vec<_>>();
            common.sort_by_key(|(why, n)| (std::cmp::Reverse(*n), *why));
            for (why, n) in common.into_iter().take(10) {
                println!("{n:5}  {why}");
            }
        }
    }
    Ok(())
}
