//! Lox checks C++23 word functions with AnTT and compiles AnTT back to FTLC.
mod arena;
mod assess;
mod circuit;
mod claims;
mod concurrent;
mod coverage;
mod cpp;
mod decision;
mod frontend;
mod outline;
mod pluplu;
mod portable;
mod profile;
mod project;
mod proof;
mod regression;
mod reports;
mod rules;
mod status;
mod unit;
mod vectors;

use anyhow::{Context, Result, bail, ensure};
use clap::{Parser, ValueEnum};
use lox::{ir::Function, reverse};
use regex::Regex;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    env, fs,
    os::unix::process::parent_id,
    path::{Path, PathBuf},
    process::{Command, ExitCode},
    thread,
    time::Duration,
};

#[derive(Clone, Copy, ValueEnum, PartialEq)]
enum Action {
    /// Provide the C++ model requested by Rat from a project snapshot.
    Claims,
    /// Inventory the C++ bodies Lox can translate, without running any proof.
    Coverage,
    /// Review unfinished claims from a verdicts-1 report.
    Work,
    /// Compare an independent baseline with a second set of verdicts.
    Compare,
    /// Check a Rat replay against an independently saved Den history.
    Status,
    /// Assess one function or a complete C++ file, reporting every open claim.
    Assess,
    /// Emit a portable verdicts-1 report.
    Verdicts,
    /// Prove a built-in function with the installed compilers and kernels.
    Doctor,
    /// List definitions in an exact UTF-8 buffer without proving them.
    Functions,
    /// Emit AnTT without making a proof claim.
    Model,
    /// Check all selected equalities with both AnTT kernels.
    Check,
    /// Save FTLC units and evidence in a new directory.
    Build,
    /// Repeat a saved build or C++ assessment using the same selection and contracts.
    Verify,
}

#[derive(Parser)]
#[command(
    version,
    about = "Check C++23 word functions with AnTT or compile AnTT to FTLC"
)]
struct Options {
    #[arg(value_enum)]
    action: Action,
    /// A C++ translation unit, an AnTT file, or a PluPlu checkout.
    #[arg(default_value = ".")]
    input: PathBuf,
    /// Build or assessment directory for verify.
    saved: Option<PathBuf>,
    /// Select a function, repeatable.
    #[arg(long, value_name = "NAME")]
    only: Vec<String>,
    /// Resolve files below this root and emit a relocatable C++ model.
    #[arg(long)]
    project_root: Option<PathBuf>,
    /// AnTT specification (default FILE.antt).
    #[arg(long)]
    spec: Option<PathBuf>,
    /// Optional AnTT companion defining proof_NAME.
    #[arg(long)]
    proof: Option<PathBuf>,
    /// Prove definedness and lifetime obligations only, with no result claim.
    #[arg(long, conflicts_with_all = ["spec","proof"])]
    safety_only: bool,
    /// Path to PluPlu's C++ compiler.
    #[arg(long, env = "FTLC")]
    ftlc: Option<PathBuf>,
    /// AnTT timeout in seconds.
    #[arg(long, default_value_t = 120)]
    timeout: u64,
    /// Run the linked PluPlu program over the pinned release fixtures.
    #[arg(long)]
    suite: bool,
    /// Run the corpus under FTLC UBSan and Clang ASan and UBSan.
    #[arg(long, requires = "suite")]
    sanitize: bool,
    /// Measure execution coverage in a separate Clang build of the same sources.
    #[arg(long, requires = "suite")]
    instrument: bool,
    /// Concurrent PluPlu processes for the release suite.
    #[arg(long, default_value_t = 3)]
    jobs: usize,
    /// Also check this complete Lean export with both PluPlu kernels.
    #[arg(long, value_name = "NDJSON")]
    export: Vec<PathBuf>,
    /// Print a machine-readable report.
    #[arg(long)]
    json: bool,
    /// Read an unsaved buffer on standard input (functions only).
    #[arg(long)]
    stdin: bool,
    /// Compare rules with an exported approved-rules-1 file.
    #[arg(long)]
    approved: Option<PathBuf>,
    /// Require approval of every selected contract.
    #[arg(long, requires = "approved")]
    require_reviewed: bool,
    /// Minimum observation time (Unix seconds) for Rat replay comparisons.
    #[arg(long, default_value_t = 0)]
    since: u64,
    /// Write a new output directory.
    #[arg(long)]
    out: Option<PathBuf>,
}

fn digest(x: impl AsRef<[u8]>) -> String {
    format!("{:x}", Sha256::digest(x))
}

fn compiler(opt: &Options) -> Result<PathBuf> {
    if let Some(path) = &opt.ftlc {
        if path.is_file() {
            return Ok(path.canonicalize()?);
        }
        if path.components().count() > 1 {
            bail!("cannot find {}", path.display());
        }
    } else {
        for base in [
            PathBuf::from(env!("CARGO_MANIFEST_DIR")),
            env::current_dir()?,
            opt.input.clone(),
        ] {
            let path = base.join(".tools/ftlc/bin/ftlc");
            if path.is_file() {
                return Ok(path.canonicalize()?);
            }
        }
    }
    let name = opt.ftlc.as_deref().unwrap_or(Path::new("ftlc"));
    env::split_paths(&env::var_os("PATH").unwrap_or_default())
        .map(|p| p.join(name))
        .find(|p| p.is_file())
        .context("set FTLC to the compiler used by PluPlu or run make lox-check")
}

fn artifacts(dir: &Path) -> Result<Value> {
    ensure!(
        dir.is_dir()
            && !dir.is_symlink()
            && dir.join("src").is_dir()
            && !dir.join("src").is_symlink(),
        "expected regular project directories"
    );
    let mut hashes = json!({});
    for prefix in ["", "src"] {
        for entry in fs::read_dir(dir.join(prefix))? {
            let path = entry?.path();
            let name = path.strip_prefix(dir)?;
            if name == Path::new("src") || name == Path::new("report.json") {
                continue;
            }
            ensure!(
                path.is_file() && !path.is_symlink(),
                "unexpected build entry {}",
                name.display()
            );
            hashes[name.to_str().context("non-UTF8 artifact")?] = json!(digest(fs::read(&path)?));
        }
    }
    Ok(hashes)
}

fn compare(dir: &Path, fresh: &Value, claims: &[String]) -> Result<()> {
    let mut saved: Value = serde_json::from_slice(&fs::read(dir.join("report.json"))?)?;
    ensure!(
        saved["sha256"] == artifacts(dir)?,
        "saved files have changed"
    );
    for unit in fresh["units"]
        .as_array()
        .context("missing compilation units")?
    {
        let source = unit["source"].as_str().context("missing unit path")?;
        let previous = saved["units"]
            .as_array()
            .and_then(|units| units.iter().find(|u| u["source"] == source))
            .with_context(|| format!("no saved unit for {source}"))?;
        ensure!(
            previous["preprocessed_sha256"] == unit["preprocessed_sha256"],
            "FTLC input changed for {source}, including its headers"
        );
    }
    // Timing and message order can differ. Both logs must have the same
    // claims and trust reports, with exactly the same two executables.
    let hashes = proof::evidence(&fs::read_to_string(dir.join("kernels.log"))?, claims)?;
    ensure!(
        fresh["antt_sha256"] == json!(hashes),
        "different AnTT tools"
    );
    saved["sha256"]["kernels.log"] = fresh["sha256"]["kernels.log"].clone();
    ensure!(
        saved == *fresh,
        "saved build does not match the fresh check"
    );
    Ok(())
}

fn build(opt: &Options, dir: &Path, snapshot: Option<&claims::Snapshot>) -> Result<Value> {
    let source = if let Some(s) = snapshot {
        s.path()
    } else {
        opt.input
            .canonicalize()
            .with_context(|| format!("cannot open {}", opt.input.display()))?
    };
    let ftlc = compiler(opt)?;
    let version = String::from_utf8(frontend::output(Command::new(&ftlc).arg("--version"))?)?;
    let version = version
        .lines()
        .find(|s| s.starts_with("ftlc "))
        .context("compiler did not identify itself as FTLC")?;
    let clang = frontend::Reader::new(&ftlc)?;
    let mut report = json!({"format":"lox-check-1","input":source,"ftlc":version,"flags":frontend::FLAGS,"libclang":clang::get_version(),
        "compiler_sha256":digest(fs::read(&ftlc)?)});
    if let Some(s) = snapshot {
        let library = clang_sys::get_library().context("libclang was not loaded")?;
        report["libclang_sha256"] = json!(digest(fs::read(library.path())?));
        if s.include_root().is_some() {
            report["flags"] = json!(["-std=c++23", "-O3", "-I", "."]);
        }
    }
    let mut units = Vec::new();
    let mut coverage = cpp::Coverage::default();
    let mut fs: Vec<Function> = Vec::new();
    let mut unit = |path: &Path, targets: Vec<String>, generated: bool| -> Result<()> {
        let obj = dir
            .join(path.file_name().context("no filename")?)
            .with_extension("o");
        let text = frontend::compile_in(
            &ftlc,
            path,
            &obj,
            generated,
            snapshot.and_then(claims::Snapshot::include_root),
        )?;
        let mut record = unit::read(path, &obj, generated)?;
        let hash = if let Some(s) = snapshot {
            digest(s.normalize(&text, &mut record)?)
        } else {
            digest(&text)
        };
        let models = clang
            .parse(&text, |root, parsed| {
                if source.is_dir() {
                    coverage.inspect(root, parsed, path, Some(dir))?;
                }
                frontend::select(root, &targets)
            })
            .with_context(|| format!("typed extraction for {}", path.display()))?;
        let bindings = models
            .iter()
            .zip(&targets)
            .map(|(t, id)| json!({"symbol":id, "inputs":t.inputs, "domain":t.domain,"output_signed":t.output_signed,"instances":t.instances}))
            .collect::<Vec<_>>();
        let functions = models
            .into_iter()
            .map(frontend::Translation::into_total)
            .collect::<Result<Vec<_>>>()?;
        if source.is_dir() {
            let name = path.file_name().and_then(|p| p.to_str()).unwrap();
            let entries = pluplu::TARGETS.iter().filter(|(file, _, _)| *file == name);
            for (mut f, (_, _, public)) in functions.into_iter().zip(entries) {
                f.name = public.to_string();
                fs.push(f);
            }
        } else {
            fs.extend(functions);
        }
        let mut info = json!({"source":if generated {Path::new("generated.cpp")} else {path},
            "selected":targets,"bindings":bindings,"preprocessed_sha256":hash,"ftlc_unit":record});
        if opt.action == Action::Model {
            fs::remove_file(&obj)?;
        } else {
            info["object"] = json!(obj.file_name().and_then(|f| f.to_str()));
        }
        units.push(info);
        Ok(())
    };
    let spec;
    let mut proof = opt.proof.as_ref().map(fs::read_to_string).transpose()?;
    if source.is_dir() {
        ensure!(
            opt.spec.is_none() && opt.only.is_empty() && proof.is_none(),
            "the PluPlu profile has fixed targets, select a .cpp file for --only"
        );
        spec = Some(pluplu::SPEC.to_string());
        proof = Some(pluplu::PROOF.to_string());
        let project = project::read(&source)?;
        for path in &project.units {
            let selected = pluplu::TARGETS
                .iter()
                .filter(|(file, _, _)| path.ends_with(*file))
                .map(|(_, name, _)| name.to_string())
                .collect();
            unit(path, selected, false)?;
        }
        ensure!(
            fs.len() == pluplu::TARGETS.len(),
            "missing PluPlu profile definitions"
        );
        fs.sort_by_key(|f| pluplu::TARGETS.iter().position(|(_, _, n)| *n == f.name));
        report["coverage"] = coverage.save(dir)?;
        if opt.action != Action::Model {
            project.link(&ftlc, dir)?;
            report["program"] = json!("pluplu");
        }
        ensure!(
            project == project::read(&source)?,
            "PluPlu sources changed during build"
        );
        report["inputs"] = json!(project.inputs);
    } else if source.extension().is_some_and(|x| x == "antt") {
        ensure!(opt.spec.is_none(), "AnTT input is itself the specification");
        let original = fs::read_to_string(&source)?;
        let (code, header, names) =
            reverse::generate(&original, &opt.only).map_err(anyhow::Error::msg)?;
        let cpp = dir.join("generated.cpp");
        fs::write(&cpp, code)?;
        fs::write(dir.join("generated.h"), header)?;
        unit(&cpp, names, true)?;
        spec = Some(original);
    } else {
        ensure!(
            matches!(
                source.extension().and_then(|s| s.to_str()),
                Some("cpp" | "cc" | "cxx")
            ),
            "expected FILE.cpp, FILE.antt or a PluPlu checkout"
        );
        let sibling = source.with_extension("antt");
        spec = match &opt.spec {
            Some(path) => Some(fs::read_to_string(path)?),
            None if snapshot.is_none() && sibling.is_file() => Some(fs::read_to_string(sibling)?),
            None => None,
        };
        ensure!(
            spec.is_some() || opt.action == Action::Model,
            "missing specification, supply --spec FILE.antt or use model --only NAME"
        );
        let targets = if opt.only.is_empty() {
            Regex::new(r"(?m)^abbrev pub (\w+)\s*:")?
                .captures_iter(spec.as_deref().unwrap_or(""))
                .map(|c| c[1].to_string())
                .collect()
        } else {
            opt.only.clone()
        };
        ensure!(
            !targets.is_empty(),
            "select at least one target with --only NAME"
        );
        unit(&source, targets, false)?;
    }
    proof::project(dir, &fs, spec.as_deref(), proof.as_deref())?;
    let mut claims = Vec::new();
    if opt.action == Action::Model {
        report["status"] = json!("model");
    } else {
        claims = fs
            .iter()
            .map(|f| format!("lox.checked_{}", f.name))
            .collect();
        report["antt_sha256"] = json!(proof::replay(dir, &claims, opt.timeout)?);
        report["kernels"] = json!(["new", "proved"]);
        report["status"] = json!("checked");
    }
    report["claims"] = json!(claims);
    if !opt.export.is_empty() {
        report["exports"] = arena::exports(&opt.export, dir, opt.jobs, opt.timeout)?;
    }
    if opt.suite {
        report["drivers"] = regression::drivers(&source, &ftlc, dir, opt.timeout)?;
        report["suite"] = arena::matrix(&source, dir, opt.jobs, opt.timeout)?;
        if opt.sanitize {
            report["sanitizers"] =
                regression::sanitize(&source, &ftlc, dir, opt.jobs, opt.timeout)?;
        }
        if opt.instrument {
            report["execution"] =
                profile::measure(&source, dir, opt.jobs, opt.timeout, &opt.export)?;
        }
        ensure!(
            json!(project::read(&source)?.inputs) == report["inputs"],
            "sources changed during tests"
        );
    }
    report["units"] = json!(units);
    report["functions"] = json!(
        fs.iter()
            .map(|f| json!({"name":f.name,"location":f.location}))
            .collect::<Vec<_>>()
    );
    report["sha256"] = artifacts(dir)?;
    if let Some(s) = snapshot {
        s.finish(&mut report)?;
    }
    fs::write(dir.join("report.json"), serde_json::to_vec_pretty(&report)?)?;
    if let Some(saved) = &opt.saved {
        compare(saved, &report, &claims)?;
        report["verified"] = json!(saved);
    }
    Ok(report)
}

fn run(opt: &mut Options) -> Result<()> {
    ensure!(
        !opt.safety_only
            || matches!(
                opt.action,
                Action::Assess | Action::Verdicts | Action::Verify
            ),
        "--safety-only applies to C++ assessments"
    );

    if opt.action == Action::Coverage {
        return coverage::run(opt);
    }
    let request = if opt.action == Action::Claims {
        Some(claims::request(opt)?)
    } else {
        None
    };
    let snapshot = opt
        .project_root
        .as_ref()
        .map(|_| claims::Snapshot::open(opt))
        .transpose()?;
    if matches!(opt.action, Action::Work | Action::Compare | Action::Status) {
        return reports::run(opt);
    }
    if opt.action == Action::Verify {
        let saved = opt.saved.as_ref().context("verify takes INPUT BUILD_DIR")?;
        let path = saved.join("report.json");
        ensure!(opt.out.is_none(), "verify does not take --out");
        ensure!(
            path.is_file() && !path.is_symlink(),
            "expected a saved report"
        );
        let report: Value = serde_json::from_slice(&fs::read(&path)?)?;
        if report["format"] == "lox-assessment-1" {
            return assess::verify(opt, saved, report);
        }
        ensure!(
            !opt.safety_only,
            "--safety-only requires a saved assessment"
        );
    }
    if matches!(
        opt.action,
        Action::Assess | Action::Verdicts | Action::Doctor
    ) {
        return assess::run(opt);
    }
    if opt.action == Action::Functions {
        let text = if opt.stdin {
            std::io::read_to_string(std::io::stdin())?
        } else {
            fs::read_to_string(&opt.input)?
        };
        let path = std::path::absolute(&opt.input)?;
        let data = outline::report(&path, &text)?;
        if opt.json {
            println!("{data}");
        } else {
            for item in data["functions"].as_array().unwrap() {
                println!("{}  {}", item["line"], item["id"].as_str().unwrap());
            }
        }
        return Ok(());
    }
    ensure!(!opt.stdin, "--stdin only applies to functions");
    ensure!(
        (!opt.suite && opt.export.is_empty())
            || (opt.input.is_dir() && opt.action != Action::Model),
        "--suite and --export require a PluPlu build, check or verify"
    );
    ensure!(
        opt.action != Action::Build || opt.out.is_some(),
        "build requires --out DIR"
    );
    ensure!(
        opt.saved.is_some() == (opt.action == Action::Verify),
        "verify takes INPUT BUILD_DIR"
    );
    ensure!(
        opt.out.is_none() || opt.saved.is_none(),
        "verify does not take --out"
    );
    if let Some(out) = &opt.out {
        ensure!(!out.exists(), "output already exists: {}", out.display());
    }
    let temp = tempfile::tempdir()?;
    let dir = temp.path();
    let report = build(opt, dir, snapshot.as_ref())?;
    let engine_run = request
        .as_ref()
        .map(|req| claims::result(req, opt, &report, dir))
        .transpose()?;
    if let Some(out) = &opt.out {
        if let Some(p) = out.parent() {
            fs::create_dir_all(p)?;
        }
        fs::create_dir(out)?;
        fs::create_dir(out.join("src"))?;
        for key in report["sha256"]
            .as_object()
            .unwrap()
            .keys()
            .map(String::as_str)
            .chain(["report.json"])
            .chain(engine_run.as_ref().map(|_| "result.json"))
        {
            fs::copy(dir.join(key), out.join(key))?;
        }
    }
    if let Some(run) = engine_run {
        println!("{run}");
    } else if opt.json {
        println!("{report}");
    } else if opt.action == Action::Model {
        print!("{}", fs::read_to_string(dir.join("src/Code.antt"))?);
    } else {
        println!("{}", report["ftlc"].as_str().unwrap());
        if let Some(c) = report.get("coverage") {
            println!(
                "{} FTLC units compiled and linked, {} typed C++ definitions. Native image matches direct build.",
                c["units"], c["definitions"]
            );
        }
        if let Some(s) = report.get("suite") {
            println!(
                "{} cases passed across {} executions of PluPlu",
                s["cases"], s["runs"]
            );
        }
        if let Some(rows) = report["exports"].as_array() {
            for row in rows {
                println!(
                    "{} records accepted by PluPlu, zero disagreements in {}",
                    row["records"], row["input"]
                );
            }
        }
        let functions = report["functions"].as_array().unwrap();
        for f in functions {
            println!(
                "  checked {}  {}",
                f["name"].as_str().unwrap(),
                f["location"].as_str().unwrap()
            );
        }
        let count = functions.len();
        let noun = if count == 1 { "equality" } else { "equalities" };
        println!("{count} {noun} checked by AnTT (new and proved)");
        if let Some(out) = &opt.out {
            println!("Saved {}", out.display());
        }
        if let Some(saved) = &opt.saved {
            println!("Verified {}", saved.display());
        }
    }
    Ok(())
}

#[derive(Debug)]
struct Reported(u8);
impl std::fmt::Display for Reported {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str("assessment incomplete")
    }
}
impl std::error::Error for Reported {}

/// Run on a stack with room for the nesting the frontend allows, even
/// without optimization.
fn roomy<T: Send + 'static>(job: impl FnOnce() -> T + Send + 'static) -> T {
    let worker = thread::Builder::new().stack_size(64 << 20).spawn(job);
    let result = worker.expect("a thread for the checker").join();
    result.unwrap_or_else(|panic| std::panic::resume_unwind(panic))
}

/// Tells the process that does the work the id of the one that waits for it.
const WAITING: &str = "LOX_PARENT";

/// Do the work in a child process. libclang recurses without a limit, and
/// its crash would end this process without a word. Here it becomes an error
/// like any other.
fn apart() -> Result<ExitCode> {
    let status = Command::new(env::current_exe()?)
        .args(env::args_os().skip(1))
        .env(WAITING, std::process::id().to_string())
        .status()
        .context("cannot start the checker")?;
    match status.code() {
        Some(code @ 0..=2) => Ok(ExitCode::from(code as u8)),
        _ => bail!(
            "the checker stopped early ({status}), perhaps because the source is nested too deeply for libclang"
        ),
    }
}

fn main() -> ExitCode {
    let mut opt = Options::parse();
    let json = opt.json;
    let parent = parent_id();
    let result = if env::var(WAITING).is_ok_and(|id| id == parent.to_string()) {
        // Without the parent, nobody needs the answer.
        thread::spawn(move || {
            while parent_id() == parent {
                thread::sleep(Duration::from_millis(200));
            }
            std::process::exit(2)
        });
        roomy(move || run(&mut opt)).map(|()| ExitCode::SUCCESS)
    } else {
        apart()
    };
    let e = match result {
        Ok(code) => return code,
        Err(e) => e,
    };
    if let Some(r) = e.downcast_ref::<Reported>() {
        return ExitCode::from(r.0);
    }
    let refused = e.is::<proof::Refused>();
    if json {
        println!(
            "{}",
            json!({"status":if refused{"refused"}else{"inconclusive"},"error":format!("{e:#}")})
        );
    } else {
        eprintln!("lox: {e:#}");
    }
    ExitCode::from(if refused { 1 } else { 2 })
}

#[cfg(test)]
#[path = "../tests/compiled/program.rs"]
mod compiled;
#[cfg(test)]
mod random;
#[cfg(test)]
mod tests;
