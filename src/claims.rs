//! Lox's side of Rat's engine protocol. The model is a proof input.
//! Rat decides whether to reuse it, and Box owns the equality claim.
use crate::{Action, Options, compiler, digest, unit::Unit};
use anyhow::{Context, Result, bail, ensure};
use regex::Regex;
use serde::Deserialize;
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::ErrorKind,
    path::{Path, PathBuf},
};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    format: String,
    engine: String,
    operation: String,
    root: String,
    target: String,
    units: [Selection; 1],
    claims: [Value; 0],
    supplied: [Value; 0],
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Selection {
    name: String,
    source: String,
    symbol: String,
}

pub struct RequestInfo {
    pub unit: String,
    pub target: String,
}

pub fn request(opt: &mut Options) -> Result<RequestInfo> {
    ensure!(
        opt.out.is_some()
            && opt.only.is_empty()
            && opt.saved.is_none()
            && opt.project_root.is_none()
            && opt.spec.is_none()
            && opt.proof.is_none()
            && !opt.stdin
            && !opt.suite
            && opt.export.is_empty()
            && opt.approved.is_none(),
        "expected lox claims REQUEST.json --out DIR"
    );
    let req: Request =
        serde_json::from_slice(&fs::read(&opt.input)?).context("reading Lox engine request")?;
    ensure!(
        req.format == "engine-request-1"
            && req.engine == "lox"
            && req.operation == "model"
            && req.root == "."
            && req.claims.is_empty()
            && req.supplied.is_empty(),
        "expected one Lox model unit in the current snapshot"
    );
    let [u] = req.units;
    ensure!(
        !u.name.is_empty()
            && u.name
                .bytes()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'_' | b'-')),
        "invalid Lox unit name"
    );
    validate(&u.source)?;
    ensure!(!u.symbol.is_empty(), "missing C++ symbol");
    opt.action = Action::Model;
    opt.project_root = Some(".".into());
    opt.input = u.source.into();
    opt.only = vec![u.symbol];
    Ok(RequestInfo {
        unit: u.name,
        target: req.target,
    })
}

fn validate(path: &str) -> Result<()> {
    ensure!(
        !path.contains(['\\', ':', '"', '\0', '\n', '\r'])
            && path.split('/').all(|p| !matches!(p, "" | "." | "..")),
        "expected a project-relative file path, got {path:?}"
    );
    Ok(())
}

/// Look at every component, including an intermediate directory. Canonicalizing
/// only at the end would incorrectly allow links between two files in the tree.
fn regular(root: &Path, path: &str) -> Result<bool> {
    validate(path)?;
    let mut p = root.to_owned();
    for piece in path.split('/') {
        p.push(piece);
        match p.symlink_metadata() {
            Ok(m) => ensure!(!m.is_symlink(), "symbolic link in project input {path}"),
            Err(e) if e.kind() == ErrorKind::NotFound => return Ok(false),
            Err(e) => return Err(e.into()),
        }
    }
    ensure!(
        p.is_file() && p.canonicalize()? == p,
        "not a regular project file: {path}"
    );
    Ok(true)
}

pub struct Snapshot {
    pub root: PathBuf,
    pub source: String,
    files: BTreeMap<String, String>,
    absent: BTreeSet<String>,
    search: BTreeMap<String, Vec<String>>,
}

impl Snapshot {
    pub fn open(opt: &Options) -> Result<Self> {
        ensure!(
            opt.action == Action::Model
                && !opt.only.is_empty()
                && opt.spec.is_none()
                && opt.proof.is_none(),
            "--project-root requires model --only without a companion"
        );
        let root = opt
            .project_root
            .as_ref()
            .context("missing snapshot root")?
            .canonicalize()?;
        let source = if opt.input.is_absolute() {
            opt.input
                .strip_prefix(&root)
                .context("source outside project")?
        } else {
            &opt.input
        };
        let source = source
            .to_str()
            .context("expected UTF-8 source")?
            .to_string();
        ensure!(
            matches!(
                Path::new(&source).extension().and_then(|s| s.to_str()),
                Some("cpp" | "cc" | "cxx")
            ),
            "expected a C++ translation unit"
        );
        ensure!(regular(&root, &source)?, "missing source {source}");
        let mut s = Self {
            root,
            source,
            files: BTreeMap::new(),
            absent: BTreeSet::new(),
            search: BTreeMap::new(),
        };
        s.scan()?;
        Ok(s)
    }

    // In this mode the search order is the directory of the including file,
    // then the project root. Record misses as well as hits so creating a
    // nearer header invalidates an otherwise unchanged extraction.
    fn scan(&mut self) -> Result<()> {
        let quoted = Regex::new(r#"^\s*#\s*include\s*"([^"]+)"\s*(?://.*)?$"#)?;
        let mut queue = vec![self.source.clone()];
        while let Some(file) = queue.pop() {
            if self.files.contains_key(&file) {
                continue;
            }
            ensure!(self.files.len() < 4096, "include graph too large");
            let text = fs::read_to_string(self.root.join(&file))?;
            self.files.insert(file.clone(), digest(&text));
            let folder = Path::new(&file).parent().unwrap();
            let mut dirs = vec![folder.to_string_lossy().to_string()];
            if !dirs[0].is_empty() {
                dirs.push(String::new());
            }
            self.search.insert(file.clone(), dirs.clone());
            let logical = text.replace("\\\r\n", "").replace("\\\n", "");
            for line in logical.lines() {
                ensure!(
                    !line.contains("__has_include") && !line.contains("__FILE__"),
                    "untracked include or path test in {file}"
                );
                let Some(directive) = line.trim_start().strip_prefix('#') else {
                    continue;
                };
                let directive = directive.trim_start();
                if !directive.starts_with("include") && !directive.starts_with("import") {
                    continue;
                }
                let capture = quoted.captures(line).with_context(|| {
                    format!("expected a literal quoted project include in {file}")
                })?;
                let include = &capture[1];
                validate(include)?;
                for prefix in &dirs {
                    let name = Path::new(prefix)
                        .join(include)
                        .to_string_lossy()
                        .to_string();
                    if regular(&self.root, &name)? {
                        queue.push(name);
                        break;
                    }
                    self.absent.insert(name);
                }
            }
        }
        Ok(())
    }

    pub fn path(&self) -> PathBuf {
        self.root.join(&self.source)
    }

    pub fn include_root(&self) -> Option<&Path> {
        (self.files.len() > 1 || !self.absent.is_empty()).then_some(self.root.as_path())
    }

    pub fn relative(&self, path: &Path) -> Result<String> {
        let s = path
            .strip_prefix(&self.root)
            .with_context(|| format!("input outside project root: {}", path.display()))?
            .to_str()
            .context("non-UTF8 file")?;
        ensure!(self.files.contains_key(s), "unidentified project input {s}");
        Ok(s.to_string())
    }

    pub fn normalize(&self, text: &str, record: &mut Unit) -> Result<String> {
        ensure!(
            self.files.get(&self.source) == Some(&record.source_sha256),
            "source drift"
        );
        let headers = std::mem::take(&mut record.headers);
        for (file, hash) in headers {
            let name = self.relative(&file)?;
            ensure!(
                self.files.get(&name) == Some(&hash),
                "header changed: {name}"
            );
            record.headers.insert(PathBuf::from(name), hash);
        }
        let marker = Regex::new(r#"^#\s+\d+\s+"([^"]+)"(?:\s|$)"#)?;
        let mut out = String::new();
        for line in text.split_inclusive('\n') {
            if let Some(m) = marker.captures(line) {
                let file = m.get(1).unwrap();
                let name = self.relative(Path::new(file.as_str()))?;
                out.push_str(&line[..file.start()]);
                out.push_str(&name);
                out.push_str(&line[file.end()..]);
            } else {
                ensure!(
                    !line.trim_start().starts_with("#include"),
                    "a toolchain header cannot be identified"
                );
                out.push_str(line);
            }
        }
        Ok(out)
    }

    pub fn finish(&self, report: &mut Value) -> Result<()> {
        for (name, hash) in &self.files {
            ensure!(
                regular(&self.root, name)? && &digest(fs::read(self.root.join(name))?) == hash,
                "project file changed: {name}"
            );
        }
        for name in &self.absent {
            ensure!(!regular(&self.root, name)?, "header search changed: {name}");
        }
        report["input"] = json!(self.source);
        report["search"] = json!(self.search);
        report["inputs"] = json!(
            self.files
                .iter()
                .map(|(path, hash)| json!({"path":path,"sha256":hash}))
                .chain(
                    self.absent
                        .iter()
                        .map(|path| json!({"path":path,"absent":true}))
                )
                .collect::<Vec<_>>()
        );
        report["units"][0]["source"] = json!(self.source);
        for f in report["functions"]
            .as_array_mut()
            .context("missing model functions")?
        {
            let (file, line) = f["location"]
                .as_str()
                .context("missing location")?
                .rsplit_once(':')
                .context("malformed location")?;
            let path = self.relative(Path::new(file))?;
            f["location"] = json!(format!("{path}:{line}"));
        }
        ensure!(
            !report
                .to_string()
                .contains(self.root.to_str().context("non-UTF8 project")?),
            "absolute project path in model"
        );
        Ok(())
    }
}

pub fn result(info: &RequestInfo, opt: &Options, report: &Value, dir: &Path) -> Result<Value> {
    let target = match report["units"][0]["ftlc_unit"]["target"].as_str() {
        Some("a64-macos") => "aarch64-macos",
        Some("a64-linux") => "aarch64-linux",
        Some("x64-linux") => "x86_64-linux",
        _ => bail!("unrecognized FTLC target"),
    };
    ensure!(
        info.target == target,
        "FTLC target is {target}, requested {}",
        info.target
    );
    let exe = compiler(opt)?.canonicalize()?;
    ensure!(
        json!(digest(fs::read(&exe)?)) == report["compiler_sha256"],
        "FTLC has changed"
    );
    let file = exe
        .file_name()
        .and_then(|n| n.to_str())
        .context("FTLC file name")?;
    let mut inputs = report["inputs"]
        .as_array()
        .context("missing Lox inputs")?
        .clone();
    inputs.push(json!({"path":format!("toolchain:{file}"), "sha256":report["compiler_sha256"]}));
    let result = json!({
        "format":"engine-claims-1", "engine":"lox", "version":env!("CARGO_PKG_VERSION"),"inputs":inputs,
        "tools":[{"name":"libclang","sha256":report["libclang_sha256"],"measured_by":"lox"}],
        "claims":[], "model":{"unit":info.unit,"report":"report.json","files":["src/Code.antt","src/Word.antt"]}
    });
    fs::write(dir.join("result.json"), serde_json::to_vec_pretty(&result)?)?;
    Ok(json!({"format":"engine-run-1","exit":0,"roots":{"toolchain:":exe.parent()},"changed":[]}))
}
