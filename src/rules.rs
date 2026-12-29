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
    pub definitions: Vec<Function>,
    pub safety: Vec<frontend::Obligation>,
    pub expected: Expr,
    pub actual: Expr,
    pub guard: Option<Expr>,
    pub post: bool,
}

fn ctype(bits: u8, signed: bool) -> &'static str {
    match (bits, signed) {
        (8, true) => "signed char",
        (8, false) => "unsigned char",
        (16, true) => "short",
        (16, false) => "unsigned short",
        (32, true) => "int",
        (32, false) => "unsigned",
        (64, true) => "long long",
        (64, false) => "unsigned long long",
        (1, _) => "bool",
        _ => unreachable!(),
    }
}

pub(crate) fn checked_expression(text: &str) -> Result<&str> {
    ensure!(
        !text.is_empty()
            && text.len() <= 4096
            && text
                .bytes()
                .all(|c| c.is_ascii_alphanumeric() || b"_ \t()+-*/%~!?<>=|&^:,[].".contains(&c))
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
    inputs: &[frontend::Input],
    standard: &[frontend::StandardParam],
    output_signed: bool,
    rules: &[String],
) -> Result<Rule> {
    let paths = inputs.iter().map(|p| p.path.clone()).collect::<Vec<_>>();
    let mut params = Vec::new();
    let mut aliases = Vec::new();
    let mut arrays = std::collections::BTreeMap::<String, (&str, Vec<String>)>::new();
    for (i, path) in paths.iter().enumerate() {
        ensure!(!path.starts_with("lox_input_"), "reserved contract alias");
        let alias = format!("lox_input_{i}");
        if standard
            .iter()
            .any(|s| (s.first..s.first + s.count).contains(&i))
        {
            params.push(alias);
            continue;
        }
        if let Some(member) = path.strip_prefix("this->") {
            ensure!(
                !paths.iter().any(|param| param == member),
                "field shadows a parameter: {member}"
            );
            params.push(member.to_owned());
        } else if let Some((array, index)) = path.split_once('[') {
            let def = arrays
                .entry(array.into())
                .or_insert((ctype(inputs[i].bits, inputs[i].signed), Vec::new()));
            ensure!(
                def.0 == ctype(inputs[i].bits, inputs[i].signed)
                    && index == format!("{}]", def.1.len()),
                "inconsistent array binding"
            );
            def.1.push(alias.clone());
            params.push(alias);
        } else if let Some((object, member)) = path.split_once('.') {
            let pattern = Regex::new(&format!(
                r"\b{}\s*\.\s*{}\b",
                regex::escape(object),
                regex::escape(member)
            ))?;
            aliases.push((pattern, alias.clone()));
            params.push(alias);
        } else {
            params.push(path.clone());
        }
    }
    let mut locals = String::new();
    for (array, (bits, values)) in arrays {
        ensure!(array != "result", "reserved array name");
        locals.push_str(&format!(
            "{} {array}[{}] = {{ {} }}; ",
            bits,
            values.len(),
            values.join(", ")
        ));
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
        ensure!(!line.contains("lox_head_"), "reserved loop state name");
        if line.starts_with("invariant ")
            || line.starts_with("decreases ")
            || line.starts_with("concurrent ")
        {
            continue;
        }
        for field in receiver.captures_iter(line) {
            ensure!(
                paths.contains(&format!("this->{}", &field[1])),
                "contract reads an unavailable field"
            );
        }
        ensure!(!line.contains("lox_input_"), "reserved contract alias");
        let mut line = receiver.replace_all(line, "$1").into_owned();
        for (pattern, alias) in &aliases {
            line = pattern.replace_all(&line, alias).into_owned();
        }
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
        .zip(inputs)
        .enumerate()
        .filter_map(|(i, (x, n))| {
            if let Some(s) = standard
                .iter()
                .find(|s| (s.first..s.first + s.count).contains(&i))
            {
                (i == s.first).then(|| s.signature.clone())
            } else {
                Some(format!("{} {x}", ctype(n.bits, n.signed)))
            }
        })
        .collect::<Vec<_>>()
        .join(", ");
    let ret = ctype(source.body.bits, output_signed);
    let mut cpp = String::from(
        "using u32 = unsigned; using u64 = unsigned long long; using uint32_t = u32; using uint64_t = u64; using int32_t = int; using int64_t = long long; using uint16_t = unsigned short; using int16_t = short; using int8_t = signed char; using uint8_t = unsigned char;\n",
    );
    if !standard.is_empty() {
        cpp = String::from("#include <stdint.h>\n");
        for s in standard {
            cpp.push_str(&format!("#include <{}>\n", s.header));
        }
        cpp.push_str("using u32 = unsigned; using u64 = unsigned long long;\n");
    }
    if let Some(x) = &returns {
        cpp.push_str(&format!(
            "{ret} contract({sig}) {{ {locals}return ({x}); }}\n"
        ));
    } else {
        cpp.push_str(&format!(
            "bool contract({sig}, {ret} result) {{ {locals}return {}; }}\n",
            post.join(" && ")
        ));
    }
    let mut targets = vec!["contract".to_string()];
    if !pre.is_empty() {
        cpp.push_str(&format!(
            "bool valid({sig}) {{ {locals}return {}; }}\n",
            pre.join(" && ")
        ));
        targets.push("valid".into());
    }
    let mut terms = frontend::parse(clang, &cpp, |root, _| frontend::select(root, &targets))
        .context("invalid rule")?;
    let spec = terms.remove(0);
    ensure!(
        spec.inputs.len() == inputs.len() + usize::from(returns.is_none())
            && spec
                .inputs
                .iter()
                .zip(inputs)
                .all(|(a, b)| a.bits == b.bits && a.signed == b.signed),
        "contract and function disagree on the input shape"
    );
    let mut defs = terms
        .into_iter()
        .map(frontend::Translation::into_total)
        .collect::<Result<Vec<_>>>()?;
    let mut rule = spec.code;
    let mut safety = spec.obligations;
    let guard = defs.first().map(|f| f.body.clone());
    let n = params.len();
    let mut args = source
        .inputs
        .iter()
        .enumerate()
        .map(|(i, w)| Expr::arg(*w, i))
        .collect::<Vec<_>>();
    args.push(source.body.clone());
    for check in &mut safety {
        check.condition = check.condition.substitute(&args);
        check.description = format!("contract: {}", check.description);
    }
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
        (rule.body.substitute(&args), Expr::lit(1, 1))
    } else {
        (source.body.clone(), rule.body.clone())
    };
    rule.name = source.name.clone();
    defs.push(rule);
    Ok(Rule {
        spec: word::model(&defs),
        definitions: defs,
        safety,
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
                "use lox.Code\nuse lox.Spec\nuse lox.Word\nfrom lox.Word use W8, W16, W32, W64, Bit\n\nabbrev pub Goal_{name} : Type 0\nGoal_{name} = {params} → Word.Same ({actual}) ({expected})\n"
            ),
        )?;
        Ok(())
    }
}
