//! Run C++ functions beside their models. FTLC builds the original source.
//! Clang builds it again with sanitizers, since undefined behavior can
//! return the expected value by chance.
use clang::{Accessibility, Clang, EntityKind as K, EntityVisitResult as Visit, Index};
use lox::{
    evaluate,
    ir::{Expr, mask},
};
use std::{
    collections::BTreeMap,
    env, fs,
    path::Path,
    process::Command,
    sync::{Mutex, OnceLock},
    time::Duration,
};
use wait_timeout::ChildExt;

pub type Answer<T> = Result<T, String>;

/// A function of the source, and what its model says.
#[derive(Clone)]
pub struct Subject {
    pub id: String,
    pub line: u64,
    /// Types of the parameters.
    pub types: Vec<String>,
    pub constant: bool,
    /// Path and width of everything the model reads.
    pub inputs: Vec<(String, u8)>,
    pub output: Option<u8>,
    /// The result, unless there is only a claim about it.
    pub body: Option<Expr>,
    /// Inputs that the function may write to, and what it leaves there.
    pub writes: Vec<(usize, Option<Expr>)>,
}

/// An input, and whether the model expects undefined behavior from it.
pub struct Trial {
    pub subject: usize,
    pub args: Vec<u64>,
    pub trap: bool,
}

/// What a function did.
pub struct Seen {
    pub result: u64,
    /// Final values of the receiver's fields, by input.
    pub after: BTreeMap<usize, u64>,
}

impl Subject {
    pub fn shown(&self, args: &[u64]) -> String {
        let inputs = self.inputs.iter().zip(args);
        let inputs = inputs.map(|((path, _), x)| format!("{path} = {x}"));
        format!("{} at {}", self.id, inputs.collect::<Vec<_>>().join(", "))
    }

    pub fn expect(&self, args: &[u64], what: &str, found: u64, wanted: u64) -> Answer<()> {
        if found == wanted {
            return Ok(());
        }
        let shown = self.shown(args);
        Err(format!("{shown}: {what} is {found}, not {wanted}"))
    }

    fn check(&self, args: &[u64], line: &str) -> Answer<Seen> {
        let words = line
            .split(' ')
            .map(|w| u64::from_str_radix(w, 16).map_err(|e| format!("{e} in {line}")))
            .collect::<Answer<Vec<_>>>()?;
        let (&unchanged, rest) = words.split_last().unwrap();
        let (&result, fields) = rest.split_first().unwrap();
        let mut finals = fields.iter();
        let mut after = BTreeMap::new();
        for (i, (path, bits)) in self.inputs.iter().enumerate() {
            if path.starts_with("this->") {
                after.insert(i, finals.next().unwrap() & mask(*bits));
            }
        }
        let result = result & self.output.map_or(0, mask);
        let known = |e: &Expr| evaluate::run(e, args).expect("an operation the evaluator knows");
        let unwritten = "storage outside of the declared writes unchanged";
        self.expect(args, unwritten, unchanged, 1)?;
        if let Some(body) = &self.body {
            self.expect(args, "the result", result, known(body))?;
        }
        for (i, value) in &self.writes {
            if let Some(value) = value {
                self.expect(args, &self.inputs[*i].0, after[i], known(value))?;
            }
        }
        Ok(Seen { result, after })
    }
}

/// Cut at `mark` outside of any brackets.
pub fn split<'a>(text: &'a str, mark: &str) -> Vec<&'a str> {
    let (mut depth, mut start, mut parts) = (0, 0, vec![]);
    for (i, c) in text.char_indices() {
        match c {
            '(' | '<' | '[' => depth += 1,
            ')' | '>' | ']' => depth -= 1,
            _ if depth == 0 && i >= start && text[i..].starts_with(mark) => {
                parts.push(&text[start..i]);
                start = i + mark.len();
            }
            _ => (),
        }
    }
    parts.push(&text[start..]);
    parts
}

const PRELUDE: &str = r#"
#undef main
#include <array>
#include <cstdio>
#include <cstring>
#include <span>
#include <type_traits>
#include <utility>
#include <vector>
using lox_word = unsigned long long;
// Storage without a constructor call. A field that Lox does not list keeps
// this pattern, so reading it shows.
template<class T> union lox_slot {
    T value;
    lox_slot() { std::memset(static_cast<void*>(this), 0xa5, sizeof *this); }
    ~lox_slot() {}
};
// Access is not checked in an explicit instantiation, so it can hand out
// a private function.
template<int N> struct lox_tag {};
template<class Tag, auto F> struct lox_open {
    friend constexpr auto lox_function(Tag) { return F; }
};
template<class T> void lox_put(const T& place, lox_word w) {
    T v = static_cast<T>(w);
    std::memcpy(const_cast<T*>(&place), &v, sizeof v);
}
"#;

/// A trap ends the process. Try such an input in a copy of the program.
const MAIN: &str = r#"
#ifdef LOX_TRAPS
#include <fcntl.h>
#include <sys/wait.h>
#include <unistd.h>
static void lox_try(void (*run)(const lox_word*), const lox_word* w) {
    pid_t child = fork();
    if (child == 0) {
        int none = open("/dev/null", O_WRONLY);
        dup2(none, 1);
        dup2(none, 2);
        run(w);
        _exit(0);
    }
    int status = 0;
    bool ended = child > 0 && waitpid(child, &status, 0) == child;
    std::puts(!ended ? "lost" : status == 0 ? "none" : "trap");
}
#else
static void lox_try(void (*)(const lox_word*), const lox_word*) {}
#endif
int main() {
    // The number of complete lines tells which input ended the program.
    std::setvbuf(stdout, nullptr, _IOLBF, 0);
    static lox_word w[256];
    lox_word head[2];
    while (std::fread(head, sizeof *head, 2, stdin) == 2) {
        void (*run)(const lox_word*) = nullptr;
        switch (head[0]) {
CASES        default: return 4;
        }
        if (head[1]) lox_try(run, w); else run(w);
    }
    return 0;
}
"#;

/// Build the arguments of one function from words, call it and print the
/// result, the final fields of the receiver and whether anything else has
/// changed.
fn caller(s: &Subject, number: usize, found: &Found) -> String {
    assert_eq!(s.types.len(), found.params.len(), "parameters of {}", s.id);
    let mut code = String::new();
    if found.private {
        let tag = format!("lox_tag<{number}>");
        code += &format!(
            "constexpr auto lox_function({tag});\ntemplate struct lox_open<{tag}, &::{}>;\n",
            s.id
        );
    }
    code += &format!(
        "static void lox_run_{number}(const lox_word* lox_w) {{\n    [[maybe_unused]] bool lox_shared = false;\n"
    );
    let mut objects = vec![];
    let mut args = vec![];
    let below = |name: &str| {
        let slots = s.inputs.iter().enumerate();
        slots
            .filter_map(|(i, (path, _))| {
                let rest = path.strip_prefix(name)?;
                (rest.is_empty() || rest.starts_with(['.', '['])).then(|| (i, rest.to_owned()))
            })
            .collect::<Vec<_>>()
    };
    for (i, (ty, name)) in s.types.iter().zip(&found.params).enumerate() {
        let slots = below(name);
        let p = format!("lox_p{i}");
        if ty.trim_end().ends_with('*') {
            let target = |name: &str| {
                let slots = s.inputs.iter().enumerate();
                let slots = slots.filter_map(|(i, (path, _))| {
                    let field = path.strip_prefix(name).and_then(|r| r.strip_prefix("->"));
                    let whole = path.strip_prefix('*').is_some_and(|p| p == name);
                    let place = field.map(|f| format!(".{f}"));
                    Some((i, place.or(whole.then(String::new))?))
                });
                slots.collect::<Vec<_>>()
            };
            let slots = target(name);
            code += &format!(
                "    using lox_t{i} = std::remove_cv_t<std::remove_pointer_t<{ty}>>;\n    lox_slot<lox_t{i}> {p};\n"
            );
            for (k, place) in &slots {
                code += &format!("    lox_put({p}.value{place}, lox_w[{k}]);\n");
            }
            code += &format!("    const lox_t{i} *{p}_at = &{p}.value;\n");
            // Without a difference to see, let both point to one object.
            for (j, (other, name)) in s.types.iter().zip(&found.params).enumerate().take(i) {
                if other != ty {
                    continue;
                }
                let before = target(name);
                let mut same = vec!["true".to_owned()];
                let mut more = String::new();
                for (k, rest) in &slots {
                    match before.iter().find(|(_, r)| r == rest) {
                        Some((m, _)) => same.push(format!("lox_w[{k}] == lox_w[{m}]")),
                        None => more += &format!(" lox_put(lox_p{j}.value{rest}, lox_w[{k}]);"),
                    }
                }
                code += &format!(
                    "    if (!lox_shared && {}) {{{more} {p}_at = lox_p{j}_at; lox_shared = true; }}\n",
                    same.join(" && ")
                );
            }
            args.push(format!("{p}_at"));
            objects.push(p);
            continue;
        }
        code += &format!("    using lox_t{i} = std::remove_cvref_t<{ty}>;\n");
        let element = format!("typename lox_t{i}::value_type");
        if let Some((size, _)) = slots.iter().find(|(_, rest)| rest == ".size()") {
            let count = slots.len() - 1;
            code += &format!(
                "    std::vector<{element}> {p}_data;\n    for (lox_word k = 0; k < lox_w[{size}]; ++k)\n        {p}_data.push_back(static_cast<{element}>(k < {count} ? lox_w[{size} + 1 + k] : ~k * 77u));\n    lox_t{i} {p}({p}_data);\n"
            );
            args.push(p);
            continue;
        }
        let object = if ty.contains("std::span<") {
            let data = format!("{p}_data");
            code += &format!(
                "    lox_slot<std::array<{element}, {}>> {data};\n",
                slots.len()
            );
            data
        } else {
            code += &format!("    lox_slot<lox_t{i}> {p};\n");
            p.clone()
        };
        for (k, rest) in slots {
            code += &format!("    lox_put({object}.value{rest}, lox_w[{k}]);\n");
        }
        if object == p {
            args.push(format!("{p}.value"));
        } else {
            code += &format!("    lox_t{i} {p}({object}.value);\n");
            args.push(p);
        }
        objects.push(object);
    }
    let fields = s.inputs.iter().enumerate().filter_map(|(i, (path, _))| {
        path.strip_prefix("this->")
            .map(|f| (i, format!("lox_self.value.{f}")))
    });
    let fields = fields.collect::<Vec<_>>();
    let opened = format!("lox_function(lox_tag<{number}>{{}})");
    let mut call = if found.private {
        opened.clone()
    } else {
        format!("::{}", s.id)
    };
    if found.receiver {
        let parts = split(&s.id, "::");
        let (method, owner) = parts.split_last().unwrap();
        code += &format!("    lox_slot<::{}> lox_self;\n", owner.join("::"));
        for (i, field) in &fields {
            code += &format!("    lox_put({field}, lox_w[{i}]);\n");
        }
        objects.push("lox_self".into());
        let object = if s.constant {
            "std::as_const(lox_self.value)"
        } else {
            "lox_self.value"
        };
        call = if found.private {
            format!("({object}.*{opened})")
        } else {
            format!("{object}.{method}")
        };
    }
    for o in &objects {
        code += &format!(
            "    unsigned char {o}_old[sizeof {o}]; std::memcpy({o}_old, &{o}, sizeof {o});\n"
        );
    }
    let args = args.join(", ");
    code += &if s.output.is_some() {
        format!(
            "    auto lox_r = {call}({args});\n    std::printf(\"%llx\", static_cast<lox_word>(lox_r));\n"
        )
    } else {
        format!("    {call}({args});\n    std::printf(\"0\");\n")
    };
    for (i, field) in &fields {
        code += &format!("    std::printf(\" %llx\", static_cast<lox_word>({field}));\n");
        if s.writes.iter().any(|(k, _)| k == i) {
            code += &format!("    lox_put({field}, lox_w[{i}]);\n");
        }
    }
    code += "    bool lox_same = true;\n";
    for o in &objects {
        code += &format!("    lox_same &= std::memcmp({o}_old, &{o}, sizeof {o}) == 0;\n");
    }
    code + "    std::printf(\" %d\\n\", lox_same);\n}\n"
}

fn flags() -> &'static [String] {
    static FLAGS: OnceLock<Vec<String>> = OnceLock::new();
    FLAGS.get_or_init(|| {
        let ask = |program: &str, arg: &str| {
            let out = Command::new(program).arg(arg).output().unwrap();
            assert!(out.status.success(), "{program} {arg}");
            String::from_utf8(out.stdout).unwrap().trim().to_owned()
        };
        let mut flags = vec!["-std=c++23".to_owned(), "-resource-dir".into()];
        flags.push(ask(&clangxx(), "-print-resource-dir"));
        if cfg!(target_os = "macos") {
            let sdk = ask("xcrun", "--show-sdk-path");
            let headers = format!("{sdk}/usr/include/c++/v1");
            flags.extend(["-isysroot".into(), sdk, "-nostdinc++".into()]);
            flags.extend(["-isystem".into(), headers]);
        }
        flags
    })
}

fn clangxx() -> String {
    env::var("CLANGXX").unwrap_or_else(|_| "clang++".into())
}

struct Found {
    line: u64,
    params: Vec<String>,
    receiver: bool,
    private: bool,
}

type Names = BTreeMap<String, Vec<Found>>;

/// A report lists only the inputs that a model reads.
fn names(file: &Path, extra: &[String]) -> Names {
    // The library allows one user at a time.
    static ONE: Mutex<()> = Mutex::new(());
    let _guard = ONE.lock().unwrap_or_else(|e| e.into_inner());
    let clang = Clang::new().unwrap();
    let index = Index::new(&clang, false, false);
    let mut arguments = flags().to_vec();
    let headers = extra.iter().filter(|s| s.starts_with("-I"));
    arguments.extend(headers.cloned());
    let unit = index.parser(file).arguments(&arguments).parse().unwrap();
    let mut found = Names::new();
    unit.get_entity().visit_children(|d, _| {
        if d.is_in_system_header() {
            return Visit::Continue;
        }
        if matches!(
            d.get_kind(),
            K::FunctionDecl | K::Method | K::FunctionTemplate
        ) {
            let params = d.get_children().into_iter();
            let params = params.filter(|p| p.get_kind() == K::ParmDecl);
            let params = params.map(|p| p.get_name().unwrap_or_default()).collect();
            let line = d.get_location().unwrap().get_file_location().line;
            let receiver = d.get_kind() == K::Method && !d.is_static_method();
            let all = found.entry(d.get_name().unwrap_or_default()).or_default();
            let access = d.get_accessibility();
            all.push(Found {
                line: line.into(),
                params,
                receiver,
                private: access.is_some_and(|a| a != Accessibility::Public),
            });
        }
        Visit::Recurse
    });
    found
}

fn build(compiler: &str, args: &[String], source: &Path, program: &Path) -> Answer<()> {
    let out = Command::new(compiler)
        .args(args)
        .arg(source)
        .arg("-o")
        .arg(program)
        .output()
        .unwrap();
    if out.status.success() {
        return Ok(());
    }
    let text = String::from_utf8_lossy(&out.stderr);
    Err(format!("{compiler} refused the caller\n{text}"))
}

/// The output, and why the program ended if it did not finish.
fn run(program: &Path, input: &Path) -> (String, Option<String>) {
    let [out, err] = ["out", "err"].map(|ext| program.with_extension(ext));
    let open = |path: &Path| fs::File::create(path).unwrap();
    // An abort would leave a crash report for every trap.
    let mut child = Command::new(program)
        .env("ASAN_OPTIONS", "abort_on_error=0:symbolize=0")
        .env("UBSAN_OPTIONS", "abort_on_error=0:symbolize=0")
        .stdin(fs::File::open(input).unwrap())
        .stdout(open(&out))
        .stderr(open(&err))
        .spawn()
        .unwrap();
    let problem = match child.wait_timeout(Duration::from_secs(120)).unwrap() {
        Some(status) if status.success() => None,
        Some(status) => Some(format!("{status}\n{}", fs::read_to_string(err).unwrap())),
        None => {
            child.kill().unwrap();
            child.wait().unwrap();
            Some("no answer after two minutes".into())
        }
    };
    (fs::read_to_string(out).unwrap(), problem)
}

/// Run the functions of `file` on these inputs and compare them with their
/// models. The compilers also get the `extra` arguments. Show each answer
/// to `each`, for claims that say something else.
pub fn attempt(
    extra: &[String],
    file: &Path,
    subjects: &[Subject],
    trials: &[Trial],
    mut each: impl FnMut(&Trial, &Seen) -> Answer<()>,
) -> Answer<()> {
    let names = names(file, extra);
    let mut code = format!(
        "#define main lox_original_main\n#include \"{}\"\n{PRELUDE}",
        file.canonicalize().unwrap().display()
    );
    let mut cases = String::new();
    for (number, s) in subjects.iter().enumerate() {
        let last = *split(&s.id, "::").last().unwrap();
        let same = names.get(last.split('<').next().unwrap());
        let same = same.map(Vec::as_slice).unwrap_or_default();
        let found = same
            .iter()
            .find(|f| f.line == s.line || same.len() == 1)
            .ok_or(format!("no definition of {}", s.id))?;
        code += &caller(s, number, found);
        let count = s.inputs.len();
        cases += &format!(
            "        case {number}: if (std::fread(w, sizeof *w, {count}, stdin) != {count}) return 3; run = lox_run_{number}; break;\n"
        );
    }
    code += &MAIN.replace("CASES", &cases);
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("caller.cpp");
    fs::write(&source, code).unwrap();
    let ftlc = env::var("FTLC").unwrap_or_else(|_| "ftlc".into());
    // A source can call functions of other units. FTLC leaves out what the
    // caller does not reach, and Clang does so on request.
    let reached = if cfg!(target_os = "macos") {
        "-Wl,-dead_strip"
    } else {
        "-Wl,--gc-sections"
    };
    // An optimizer could remove an undefined operation before the check.
    let sanitized = [
        "-std=c++23",
        "-O0",
        "-w",
        "-fsanitize=address,undefined",
        "-fno-sanitize-recover=all",
        "-D_LIBCPP_HARDENING_MODE=_LIBCPP_HARDENING_MODE_EXTENSIVE",
        "-DLOX_TRAPS",
        "-ffunction-sections",
        reached,
    ];
    for (name, compiler, args, traps) in [
        ("ftlc", ftlc, &["-std=c++23", "-O3"][..], false),
        ("clang", clangxx(), &sanitized, true),
    ] {
        let mut args = args.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        if traps && cfg!(target_os = "linux") {
            // GNU ld would keep functions that nothing reaches: those near data
            // of a sanitizer, and all in a unit with registered globals.
            args.extend(["-fdata-sections", "-mllvm", "-asan-globals=0"].map(String::from));
        }
        if traps && cfg!(target_os = "macos") {
            // Apple's Clang does not look for the SDK itself.
            args.extend_from_slice(flags());
            // The model has FTLC's types, so Clang needs them here too.
            let header = concat!(env!("CARGO_MANIFEST_DIR"), "/src/frontend/apple.h");
            args.extend(["-include".into(), header.into()]);
        }
        args.extend_from_slice(extra);
        let program = dir.path().join(name);
        build(&compiler, &args, &source, &program)?;
        let sent = trials.iter().filter(|t| traps || !t.trap);
        let sent = sent.collect::<Vec<_>>();
        let mut input = vec![];
        for t in &sent {
            let words = &t.args[..subjects[t.subject].inputs.len()];
            for w in [t.subject as u64, t.trap.into()].iter().chain(words) {
                input.extend(w.to_ne_bytes());
            }
        }
        let words = dir.path().join("words");
        fs::write(&words, input).unwrap();
        let (text, problem) = run(&program, &words);
        let lines = text.lines().collect::<Vec<_>>();
        for (t, line) in sent.iter().zip(&lines) {
            let s = &subjects[t.subject];
            let answer = match (t.trap, *line) {
                (true, "trap") => continue,
                (true, _) => Err(format!("{}: no undefined behavior found", s.shown(&t.args))),
                _ => s.check(&t.args, line).and_then(|seen| each(t, &seen)),
            };
            answer.map_err(|e| format!("built by {name}: {e}"))?;
        }
        if lines.len() != sent.len() || problem.is_some() {
            let last = sent.get(lines.len());
            let last = last.map(|t| subjects[t.subject].shown(&t.args));
            return Err(format!(
                "built by {name}: {}: {}",
                last.unwrap_or_default(),
                problem.unwrap_or("no answer".into())
            ));
        }
    }
    Ok(())
}
