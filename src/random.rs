//! Random functions beside their translations. Where the model gives an
//! answer, the compiled program has to give the same. Where it expects
//! undefined behavior, a sanitizer has to find some.
use crate::{
    compiled::{self, Subject, Trial},
    cpp, frontend, outline,
};
use clang::{Entity, EntityKind as K};
use lox::{
    evaluate,
    ir::{Expr, Term},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    path::Path,
};

mod writer;

/// Limits of the model, and errors a sanitizer can miss. Such an input
/// proves nothing either way.
const LIMITS: [&str; 3] = [
    "loop must exit within the unroll limit",
    "must be released before return",
    // The next variable can reuse the storage.
    "access outside the lifetime of a local",
];

struct Case {
    subject: Subject,
    checks: Vec<frontend::Obligation>,
}

fn translate(f: Entity) -> anyhow::Result<Case> {
    let t = frontend::analyze(f)?;
    let types = f.get_arguments().unwrap().into_iter();
    let types = types.map(|p| p.get_type().unwrap().get_display_name());
    Ok(Case {
        subject: Subject {
            id: cpp::name(f),
            line: f.get_location().unwrap().get_file_location().line.into(),
            types: types.collect(),
            constant: f.is_const_method(),
            inputs: t.inputs.into_iter().map(|p| (p.path, p.bits)).collect(),
            output: Some(t.code.body.bits),
            body: Some(t.code.body),
            writes: t.updates.into_iter().map(|(i, x)| (i, Some(x))).collect(),
        },
        checks: t.obligations,
    })
}

/// Can a sanitizer see the operation behind this check? Clang evaluates
/// some constant expressions itself, even undefined ones.
fn observable(check: &frontend::Obligation) -> bool {
    let own = match &check.condition.term {
        Term::App(op, xs) if op == "choose" && xs[2] == Expr::lit(1, 1) => &xs[1],
        _ => &check.condition,
    };
    evaluate::run(own, &[]).is_none() && !LIMITS.iter().any(|s| check.description.contains(s))
}

fn size(e: &Expr) -> usize {
    match &e.term {
        Term::App(_, xs) => 1 + xs.iter().map(size).sum::<usize>(),
        _ => 1,
    }
}

/// Inputs with an answer, and inputs with undefined behavior.
fn trials(case: &Case, subject: usize, state: &mut u64) -> Vec<Trial> {
    let mut known = BTreeSet::new();
    let s = &case.subject;
    let bodies = s.writes.iter().filter_map(|(_, x)| x.as_ref());
    let bodies = bodies.chain(&s.body);
    for e in bodies.chain(case.checks.iter().map(|o| &o.condition)) {
        evaluate::constants(e, &mut known);
    }
    let known = known.into_iter().collect::<Vec<_>>();
    let (mut answers, mut traps) = (BTreeSet::new(), BTreeSet::new());
    // A few models are so large that evaluating them takes most of the time.
    let size = s.body.iter().map(size).sum::<usize>();
    let size = size
        + case
            .checks
            .iter()
            .map(|o| self::size(&o.condition))
            .sum::<usize>();
    for _ in 0..(1_000_000 / size.max(1)).clamp(10, 200) {
        let mut args: Vec<u64> = vec![];
        for (_, bits) in &s.inputs {
            *state = evaluate::next(*state);
            let last = args.last().copied().unwrap_or(0);
            args.push(evaluate::sample(*state, *bits, &known, last));
        }
        let mut checks = case.checks.iter();
        match checks.find(|o| evaluate::run(&o.condition, &args) != Some(1)) {
            None if answers.len() < 40 => {
                answers.insert(args);
            }
            Some(o) if traps.len() < 4 && observable(o) => {
                traps.insert(args);
            }
            _ => (),
        }
    }
    let with = |trap| {
        move |args| Trial {
            subject,
            args,
            trap,
        }
    };
    let answers = answers.into_iter().map(with(false));
    answers.chain(traps.into_iter().map(with(true))).collect()
}

/// Set LOX_SEED for other functions and LOX_BATCHES for more of them.
#[test]
#[ignore = "requires FTLC and Clang"]
fn random_functions_match_their_compiled_code() {
    crate::roomy(compare);
}

fn compare() {
    let read = |name: &str| env::var(name).ok().and_then(|s| s.parse().ok());
    let seed = read("LOX_SEED").unwrap_or(0);
    let batches = read("LOX_BATCHES").unwrap_or(4);
    let ftlc = env::var("FTLC").unwrap_or_else(|_| "ftlc".into());
    let tmp = tempfile::tempdir().unwrap();
    let mut state = 0x6c75_785f_776f_7264;
    let [mut modeled, mut varied, mut written, mut answers, mut traps] = [0; 5];
    let mut refused = BTreeMap::<String, Vec<String>>::new();
    let mut wrong = vec![];
    for batch in 0..batches {
        let first = 1000 * batch;
        let all = (first..first + 250).map(|k| writer::function(seed, k));
        let all = all.collect::<Vec<_>>();
        written += all.len();
        let file = tmp.path().join(format!("random_{batch}.cpp"));
        let text = all.iter().map(|(_, text)| text.as_str());
        let text = format!(
            "#include <cstddef>\n#include <cstdint>\n{}",
            text.collect::<String>()
        );
        fs::write(&file, text).unwrap();
        let object = file.with_extension("o");
        let text = frontend::compile(Path::new(&ftlc), &file, &object, false).unwrap();
        let clang = frontend::Reader::new(Path::new(&ftlc)).unwrap();
        let cases = clang.parse(&text, |root, _| {
            let mut cases = vec![];
            for f in outline::functions(root) {
                let id = cpp::name(f);
                let function = matches!(f.get_kind(), K::FunctionDecl | K::Method);
                let Some((_, text)) = all.iter().find(|(name, _)| function && *name == id) else {
                    continue;
                };
                match translate(f) {
                    Ok(case) => cases.push(case),
                    Err(e) => refused
                        .entry(format!("{e:#}"))
                        .or_default()
                        .push(text.clone()),
                }
            }
            Ok(cases)
        });
        // The comparison needs the library, which has one user at a time.
        drop(clang);
        let cases = cases.unwrap();
        modeled += cases.len();
        let inputs = cases.iter().enumerate();
        let inputs = inputs.flat_map(|(i, case)| trials(case, i, &mut state));
        let inputs = inputs.collect::<Vec<_>>();
        traps += inputs.iter().filter(|t| t.trap).count();
        answers += inputs.iter().filter(|t| !t.trap).count();
        let subjects = cases.into_iter().map(|c| c.subject).collect::<Vec<_>>();
        let mut seen = vec![BTreeSet::new(); subjects.len()];
        let outcome = compiled::attempt(&[], &file, &subjects, &inputs, |t, s| {
            seen[t.subject].insert((s.result, s.after.clone()));
            Ok(())
        });
        varied += seen.iter().filter(|s| s.len() > 1).count();
        if let Err(e) = outcome {
            let source = all.iter().find(|(id, _)| e.contains(&format!("{id} at ")));
            let source = source.map_or("", |(_, text)| text);
            wrong.push(format!("{e}\n{source}"));
        }
    }
    println!("{modeled} of {written} functions, {varied} with several answers");
    println!("{answers} inputs with an answer, {traps} without");
    for (reason, functions) in &refused {
        let shortest = functions.iter().min_by_key(|s| s.len()).unwrap();
        println!("{} refused: {reason}\n{shortest}", functions.len());
    }
    assert!(wrong.is_empty(), "seed {seed}\n{}", wrong.join("\n"));
    assert!(2 * varied > written, "the test hardly tests anything");
}
