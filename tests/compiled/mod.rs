//! The kernels check that a model satisfies its rule. That the model is the
//! C++ function rests on the translator. Run the compiled function on edge
//! and random inputs, and compare each answer with the model and the rule.
use lox::{
    evaluate,
    ir::{Expr, Term, mask},
};
use serde_json::Value;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

mod program;
use program::{Answer, Seen, Subject, Trial, attempt, split};

/// Inputs drawn for each function that satisfy its precondition.
const SAMPLES: usize = 2000;
const ENOUGH: usize = 100;
/// The longest container given to a function. Lox models eight elements.
const LONGEST: u64 = 12;

/// A definition as printed for the kernels.
struct Definition {
    widths: Vec<u8>,
    body: Expr,
}

impl Definition {
    fn run(&self, args: &[u64]) -> u64 {
        assert_eq!(self.widths.len(), args.len());
        evaluate::run(&self.body, args).expect("an operation the evaluator knows")
    }
}

fn apply(op: &str, args: Vec<Expr>) -> Expr {
    let head = op.split('_').next().unwrap();
    let stem = head.trim_end_matches(|c: char| c.is_ascii_digit());
    let own = head[stem.len()..].parse::<u8>().ok();
    let bits = match stem {
        "choose" => args[1].bits,
        "wide" => 64,
        "low" => own.unwrap_or(32),
        "sx" | "zx" => 2 * own.unwrap(),
        "msb" | "nz" | "lt" | "eq" | "afterDelete" => 1,
        _ if stem.starts_with("fits") || stem.starts_with("valid") => 1,
        _ => own.unwrap_or_else(|| panic!("unknown operation {op}")),
    };
    let known = args.iter().all(|x| matches!(x.term, Term::Const(_)));
    let x = Expr::app(bits, if stem == "mux" { "choose" } else { op }, args);
    match evaluate::run(&x, &[]) {
        Some(v) if known => Expr::lit(bits, v),
        _ => x,
    }
}

fn term(tokens: &mut &[&str], widths: &[u8]) -> Expr {
    let next = |tokens: &mut &[&str]| {
        let (first, rest) = tokens.split_first().expect("incomplete term");
        *tokens = rest;
        first.to_string()
    };
    let token = next(tokens);
    if token == "(" {
        let op = next(tokens);
        let mut args = vec![];
        while tokens[0] != ")" {
            args.push(term(tokens, widths));
        }
        next(tokens);
        return apply(&op, args);
    }
    let after = |name: &str| {
        token
            .strip_prefix(name)
            .map(|n| n.parse::<usize>().unwrap())
    };
    if token == "off" || token == "on" {
        Expr::lit(1, u64::from(token == "on"))
    } else if let Some(i) = after("arg") {
        Expr::arg(widths[i], i)
    } else if let Some(n) = after("zero") {
        Expr::lit(n as u8, 0)
    } else {
        let n = after("ones").unwrap_or_else(|| panic!("unknown value {token}")) as u8;
        Expr::lit(n, mask(n))
    }
}

/// Read back the text that the kernels checked.
fn definitions(text: &str) -> BTreeMap<String, Definition> {
    let mut found = BTreeMap::new();
    let mut lines = text
        .lines()
        .filter(|s| !s.is_empty() && !s.starts_with("from ") && !s.starts_with("--"));
    while let Some(line) = lines.next() {
        let (name, signature) = line
            .strip_prefix("abbrev pub ")
            .and_then(|s| s.split_once(" : "))
            .unwrap_or_else(|| panic!("unexpected line {line}"));
        let mut widths = signature
            .split(" → ")
            .map(|t| {
                if t == "Bit" {
                    1
                } else {
                    t[1..].parse().unwrap()
                }
            })
            .collect::<Vec<u8>>();
        let output = widths.pop().unwrap();
        let (left, right) = lines.next().unwrap().split_once(" = ").unwrap();
        let args = (0..widths.len()).map(|i| format!(" arg{i}"));
        assert_eq!(
            left.trim_end(),
            format!("{name}{}", args.collect::<String>())
        );
        let spaced = right.replace('(', " ( ").replace(')', " ) ");
        let tokens = spaced.split_whitespace().collect::<Vec<_>>();
        let mut rest = &tokens[..];
        let body = term(&mut rest, &widths);
        assert!(rest.is_empty() && body.bits == output, "{line}");
        let old = found.insert(name.to_owned(), Definition { widths, body });
        assert!(old.is_none(), "two definitions of {name}");
    }
    found
}

#[derive(Clone, Copy, PartialEq)]
enum Rule {
    /// Only the model. It has been compared with a specification elsewhere.
    Model,
    Returns,
    Ensures,
    Safe,
}

/// One proved row of a report, apart from the function it is about.
struct Claim {
    rule: Rule,
    /// The state at a loop head follows the inputs of the function.
    heads: Vec<u8>,
    code: BTreeMap<String, Definition>,
    spec: BTreeMap<String, Definition>,
}

fn read(row: &Value, reports: &Path) -> (Subject, Claim) {
    assert_eq!(row["verdict"], "proved", "{row}");
    let text = |v: &Value| v.as_str().unwrap().to_owned();
    let contract = &row["rule"]["contract"];
    let signature = text(&row["signature"]);
    // Only qualifiers follow the parameters.
    let end = signature.rfind(')').unwrap();
    let params = &signature[signature.find('(').unwrap() + 1..end];
    let mut inputs = vec![];
    let mut heads = vec![];
    for t in contract["types"].as_array().unwrap() {
        let bits = t["bits"].as_u64().unwrap() as u8;
        if text(&t["path"]).starts_with("lox_head_") {
            heads.push(bits);
        } else {
            assert!(heads.is_empty(), "an input after the loop state");
            inputs.push((text(&t["path"]), bits));
        }
    }
    let rules = contract["rules"].as_array().unwrap();
    let has = |kind: &str| rules.iter().any(|r| text(r).starts_with(kind));
    let rule = if has("model") {
        Rule::Model
    } else if has("returns ") {
        Rule::Returns
    } else if has("ensures ") {
        Rule::Ensures
    } else {
        assert!(has("safe"), "a rule this comparison does not know: {row}");
        Rule::Safe
    };
    let project = reports.join(text(&row["project"]));
    let code = fs::read_to_string(project.join("src/Code.antt")).unwrap();
    let mut code = definitions(&code);
    let export = text(&row["export"]);
    if rule == Rule::Model {
        code.retain(|name, _| *name == export);
    }
    let output = if rule == Rule::Model {
        Some(code[&export].body.bits)
    } else {
        contract["output"].as_u64().map(|n| n as u8)
    };
    // An induction or a safety claim has no model of the result.
    let modeled = heads.is_empty() && rule != Rule::Safe;
    let slot = |w: &Value| inputs.iter().position(|(p, _)| w == p.as_str()).unwrap();
    let writes = contract["writes"].as_array().into_iter().flatten();
    let writes = writes.map(slot).map(|i| {
        let value = modeled.then(|| code[&format!("updated_{i}")].body.clone());
        (i, value)
    });
    let subject = Subject {
        id: text(&row["id"]),
        line: row["line"].as_u64().unwrap(),
        types: split(params, ", ")
            .into_iter()
            .filter(|t| !t.is_empty())
            .map(str::to_owned)
            .collect(),
        constant: signature[end..].contains("const"),
        output,
        body: output
            .filter(|_| modeled)
            .map(|_| code[&export].body.clone()),
        writes: writes.collect(),
        inputs,
    };
    let claim = Claim {
        rule,
        heads,
        code,
        spec: definitions(&text(&contract["spec"])),
    };
    (subject, claim)
}

impl Claim {
    /// The precondition, and whether the model claims anything at all.
    fn accepts(&self, args: &[u64]) -> (bool, bool) {
        let valid = self.spec.get("valid").is_none_or(|d| d.run(args) == 1);
        let safe = if self.heads.is_empty() {
            let mut checks = self
                .code
                .iter()
                .filter(|(name, _)| name.starts_with("safe_"));
            checks.all(|(_, d)| d.run(args) == 1)
        } else {
            // This condition also speaks about the state at the loop head.
            valid
        };
        (valid, safe)
    }

    /// Inputs for which the model claims an answer. A small domain is
    /// complete.
    fn samples(&self, s: &Subject, state: &mut u64) -> Answer<Vec<Vec<u64>>> {
        let mut known = BTreeSet::new();
        for d in self.code.values().chain(self.spec.values()) {
            evaluate::constants(&d.body, &mut known);
        }
        let known = known.into_iter().collect::<Vec<_>>();
        let sizes = || s.inputs.iter().map(|(_, n)| n).chain(&self.heads);
        let domain = sizes().map(|n| u32::from(*n)).sum::<u32>();
        let small = domain <= 12;
        let mut samples = BTreeSet::new();
        let mut draws = 0;
        let turns = if small { 1 << domain } else { 100 * SAMPLES };
        for turn in 0..turns {
            let mut rest = turn as u64;
            let mut args: Vec<u64> = vec![];
            for n in sizes() {
                let x = if small {
                    let x = rest & mask(*n);
                    rest >>= n;
                    x
                } else {
                    *state = evaluate::next(*state);
                    let last = args.last().copied().unwrap_or(0);
                    evaluate::sample(*state, *n, &known, last)
                };
                // A loop runs as often as its input says.
                let limit = match s.inputs.get(args.len()) {
                    Some((path, _)) if path.ends_with(".size()") => LONGEST,
                    _ if self.heads.is_empty() => u64::MAX,
                    _ => 4095,
                };
                args.push(if x > limit { x % (limit + 1) } else { x });
            }
            let (valid, safe) = self.accepts(&args);
            if valid && !safe {
                return Err(format!("{}: valid, but not safe", s.shown(&args)));
            }
            if safe {
                samples.insert(args);
                draws += usize::from(valid);
            }
            if !small && draws == SAMPLES {
                break;
            }
        }
        if !small && draws < ENOUGH {
            return Err(format!("{}: only {draws} valid inputs", s.id));
        }
        Ok(samples.into_iter().collect())
    }

    fn check(&self, s: &Subject, args: &[u64], seen: &Seen) -> Answer<()> {
        if !self.accepts(args).0 || matches!(self.rule, Rule::Safe | Rule::Model) {
            return Ok(());
        }
        let rule = &self.spec["subject"];
        // Lox proves `ensures result == E` as an equality with E.
        if self.rule == Rule::Returns || rule.widths.len() == args.len() {
            return s.expect(args, "the result", seen.result, rule.run(args));
        }
        let mut all = args.to_vec();
        all.extend(s.output.map(|_| seen.result));
        all.extend(s.writes.iter().map(|(i, _)| seen.after[i]));
        s.expect(args, "the postcondition", rule.run(&all), 1)
    }
}

/// Compare every row with the program made from `file`. The rows can come
/// from another version of the source, to show that a difference is found.
/// Return the number of inputs.
pub fn compare(file: &Path, rows: &[Value], reports: &Path) -> Answer<usize> {
    compare_with(&[], file, rows, reports)
}

/// The same with header folders or other units on the command line.
pub fn compare_with(
    extra: &[String],
    file: &Path,
    rows: &[Value],
    reports: &Path,
) -> Answer<usize> {
    let mut state = 0x6c75_785f_776f_7264;
    let rows = rows.iter().map(|row| read(row, reports));
    let (subjects, claims): (Vec<_>, Vec<_>) = rows.unzip();
    let mut trials = vec![];
    for (subject, (s, claim)) in subjects.iter().zip(&claims).enumerate() {
        let samples = claim.samples(s, &mut state)?.into_iter();
        trials.extend(samples.map(|args| Trial {
            subject,
            args,
            trap: false,
        }));
    }
    attempt(extra, file, &subjects, &trials, |t, seen| {
        claims[t.subject].check(&subjects[t.subject], &t.args, seen)
    })?;
    Ok(trials.len())
}
