//! Explicit result contracts are compiled independently from the body.
//! Only a pure expression tree enters the logic. Source text in a comment
//! can never introduce another declaration or an AnTT proof.
use crate::frontend;
use anyhow::{Context, Result, bail, ensure};
use clang::Clang;
use lox::{
    ir::{Expr, Function, Term},
    word,
};
use regex::Regex;
use std::{fs, path::Path};

pub struct Rule {
    pub spec: String,
    pub expected: Expr,
    pub actual: Expr,
    pub guard: Option<Expr>,
    pub post: bool,
}

fn ctype(bits: u8) -> &'static str {
    match bits {
        32 => "unsigned",
        64 => "unsigned long long",
        1 => "bool",
        _ => unreachable!(),
    }
}

fn checked_expression(text: &str) -> Result<&str> {
    ensure!(
        !text.is_empty()
            && text.len() <= 4096
            && text
                .bytes()
                .all(|c| c.is_ascii_alphanumeric() || b"_ \t()+-*/%~!?<>=|&^:,".contains(&c))
            && !text.contains("//")
            && !text.contains("/*"),
        "expected one pure contract expression"
    );
    let mut depth = 0;
    for c in text.chars() {
        if c == '(' {
            depth += 1;
        } else if c == ')' {
            depth -= 1;
        }
        ensure!(
            (0..=64).contains(&depth),
            "unbalanced or deeply nested expression"
        );
    }
    ensure!(depth == 0, "unbalanced expression");
    Ok(text)
}

fn mentions(e: &Expr, i: usize) -> bool {
    match &e.term {
        Term::Arg(j) => *j == i,
        Term::App(_, xs) => xs.iter().any(|x| mentions(x, i)),
        Term::Slice(_, x) => mentions(x, i),
        Term::Pair(x, y) => mentions(x, i) || mentions(y, i),
        Term::Const(_) => false,
    }
}

pub fn inline(
    clang: &Clang,
    source: &Function,
    params: &[String],
    rules: &[String],
) -> Result<Rule> {
    let paths = params;
    let mut params = Vec::new();
    for path in paths {
        if let Some(member) = path.strip_prefix("this->") {
            ensure!(
                !paths.iter().any(|param| param == member),
                "field shadows a parameter: {member}"
            );
            params.push(member.to_owned());
        } else {
            params.push(path.clone());
        }
    }
    ensure!(
        params.len() == source.inputs.len()
            && params.iter().all(|p| !p.is_empty()
                && p != "result"
                && p.chars().all(|c| c == '_' || c.is_ascii_alphanumeric())),
        "contracts require named parameters other than result"
    );
    let mut pre = Vec::new();
    let mut post = Vec::new();
    let mut returns = None;
    let receiver = Regex::new(r"\bthis[ \t]*->[ \t]*([A-Za-z_]\w*)")?;
    for line in rules {
        for field in receiver.captures_iter(line) {
            ensure!(
                paths.contains(&format!("this->{}", &field[1])),
                "contract reads an unavailable field"
            );
        }
        let line = receiver.replace_all(line, "$1");
        if let Some(x) = line.strip_prefix("requires ") {
            pre.push(format!("({})", checked_expression(x)?));
        } else if let Some(x) = line.strip_prefix("ensures ") {
            post.push(format!("({})", checked_expression(x)?));
        } else if let Some(x) = line.strip_prefix("returns ") {
            ensure!(
                returns.replace(checked_expression(x)?.to_owned()).is_none(),
                "duplicate returns clause"
            );
        } else {
            bail!("unknown rule {line}");
        }
    }
    ensure!(
        returns.is_some() == post.is_empty(),
        "supply either one returns or one or more ensures clauses"
    );
    let sig = params
        .iter()
        .zip(&source.inputs)
        .map(|(x, n)| format!("{} {x}", ctype(*n)))
        .collect::<Vec<_>>()
        .join(", ");
    let ret = ctype(source.body.bits);
    let mut cpp = String::from(
        "using u32 = unsigned; using u64 = unsigned long long; using uint32_t = u32; using uint64_t = u64;\n",
    );
    if let Some(x) = &returns {
        cpp.push_str(&format!("{ret} contract({sig}) {{ return ({x}); }}\n"));
    } else {
        cpp.push_str(&format!(
            "bool contract({sig}, {ret} result) {{ return {}; }}\n",
            post.join(" && ")
        ));
    }
    let mut targets = vec!["contract".to_string()];
    if !pre.is_empty() {
        cpp.push_str(&format!(
            "bool valid({sig}) {{ return {}; }}\n",
            pre.join(" && ")
        ));
        targets.push("valid".into());
    }
    let mut defs = frontend::parse(clang, &cpp, |root, _| frontend::extract(root, &targets))
        .context("invalid rule")?;
    let mut rule = defs.remove(0);
    let guard = defs.first().map(|f| f.body.clone());
    let n = params.len();
    let mut is_post = returns.is_none();
    if is_post
        && let Term::App(op, xs) = &rule.body.term
        && op == &format!("eq{}", source.body.bits)
        && xs.len() == 2
        && xs[0].term == Term::Arg(n)
        && !mentions(&xs[1], n)
    {
        rule.body = xs[1].clone();
        rule.inputs.pop();
        is_post = false;
    }
    let (actual, expected) = if is_post {
        ensure!(mentions(&rule.body, n), "ensures does not mention result");
        let mut args = source
            .inputs
            .iter()
            .enumerate()
            .map(|(i, w)| Expr::arg(*w, i))
            .collect::<Vec<_>>();
        args.push(source.body.clone());
        (rule.body.substitute(&args), Expr::lit(1, 1))
    } else {
        (source.body.clone(), rule.body.clone())
    };
    rule.name = source.name.clone();
    defs.push(rule);
    Ok(Rule {
        spec: word::model(&defs),
        actual,
        expected,
        guard,
        post: is_post,
    })
}

impl Rule {
    pub fn goals(&self, dir: &Path, source: &Function) -> Result<()> {
        if !self.post && self.guard.is_none() {
            return Ok(());
        }
        let params = word::params(source, true);
        let args = word::params(source, false);
        let name = &source.name;
        let (actual, expected) = if self.post {
            (
                format!("Spec.{name} {args} (Code.{name} {args})"),
                "Word.on".into(),
            )
        } else {
            (format!("Code.{name} {args}"), format!("Spec.{name} {args}"))
        };
        let actual = if self.guard.is_some() {
            format!("Word.choose (Spec.valid {args}) ({actual}) ({expected})")
        } else {
            actual
        };
        fs::write(
            dir.join("src/Goals.antt"),
            format!(
                "use lox.Code\nuse lox.Spec\nuse lox.Word\nfrom lox.Word use W32, W64, Bit\n\nabbrev pub Goal_{name} : Type 0\nGoal_{name} = {params} → Word.Same ({actual}) ({expected})\n"
            ),
        )?;
        Ok(())
    }
}
