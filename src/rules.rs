//! Explicit result contracts are compiled independently from the body.
//! Only a pure expression tree enters the logic. Source text in a comment
//! can never introduce another declaration or an AnTT proof.
use crate::frontend;
use anyhow::{Context, Result, bail, ensure};
use clang::{Entity, EntityKind, EntityVisitResult, TypeKind};
use lox::{
    ir::{Expr, Function, Term},
    word,
};
use regex::Regex;
use std::collections::BTreeSet;
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Equality,
    Postcondition,
    Safety,
}

pub struct Rule {
    pub spec: String,
    pub definitions: Vec<Function>,
    /// Ordered projections supplied to a postcondition, including a result if present.
    pub outputs: Vec<Function>,
    pub safety: Vec<frontend::Obligation>,
    pub expected: Expr,
    pub actual: Expr,
    pub guard: Option<Expr>,
    pub kind: Kind,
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

/// The names of integer types in a contract, with their size.
const NAMES: [(&str, usize, bool); 10] = [
    ("u32", 4, false),
    ("u64", 8, false),
    ("uint8_t", 1, false),
    ("uint16_t", 2, false),
    ("uint32_t", 4, false),
    ("uint64_t", 8, false),
    ("int8_t", 1, true),
    ("int16_t", 2, true),
    ("int32_t", 4, true),
    ("int64_t", 8, true),
];

/// Every macro of these files, also one that is undefined again. `listed` is
/// what the compiler says about the end of the unit.
pub fn macros(listed: &str, files: &[String]) -> Result<BTreeSet<String>> {
    let gap = r"(?:\s|/\*(?s:.*?)\*/)*";
    let define = Regex::new(&format!(r"(?:#|%:|\?\?=){gap}define{gap}([A-Za-z_]\w*)"))?;
    let mut found = BTreeSet::new();
    for text in files.iter().map(String::as_str).chain([listed]) {
        let text = text.replace("\\\r\n", "").replace("\\\n", "");
        found.extend(define.captures_iter(&text).map(|c| c[1].to_owned()));
    }
    Ok(found)
}

/// A contract is read apart from the program. Refuse one with a name that
/// means something else at `f`: a macro, or a word of the contract language
/// that the program declares outside of functions.
pub fn names(root: Entity, f: Entity, rules: &[String], macros: &BTreeSet<String>) -> Result<()> {
    let word = |c: char| c == '_' || c.is_ascii_alphanumeric();
    let used = rules
        .iter()
        .filter_map(|r| r.split_once(' '))
        .flat_map(|(_, r)| r.split(|c| !word(c)))
        .collect::<BTreeSet<_>>();
    if let Some(name) = used.iter().find(|w| macros.contains(**w)) {
        bail!("a contract cannot use the macro {name}");
    }
    let own = |name: &str| name == "result" || name == "old";
    let known = |name: &str| own(name) || NAMES.iter().any(|(n, ..)| *n == name);
    if !used.iter().any(|w| known(w)) {
        return Ok(());
    }
    let class = f.get_semantic_parent().map(|c| c.get_canonical_entity());
    let differs = |d: Entity| {
        let name = d.get_name().unwrap_or_default();
        if !used.contains(name.as_str()) || !known(&name) || !d.is_declaration() {
            return false;
        }
        // The library uses these two words in its own scopes.
        if own(&name) && d.is_in_system_header() && d.get_semantic_parent() != Some(root) {
            return false;
        }
        if d.get_kind() == EntityKind::FieldDecl {
            let owner = d.get_semantic_parent().map(|c| c.get_canonical_entity());
            return owner == class;
        }
        let alias = matches!(
            d.get_kind(),
            EntityKind::TypedefDecl | EntityKind::TypeAliasDecl
        );
        let expected = NAMES.iter().find(|(n, ..)| *n == name);
        !(alias
            && expected.is_some_and(|(_, size, signed)| {
                d.get_type().is_some_and(|t| {
                    let t = t.get_canonical_type();
                    t.is_integer()
                        && t.get_kind() != TypeKind::Bool
                        && t.get_sizeof().is_ok_and(|n| n == *size)
                        && t.is_signed_integer() == *signed
                })
            }))
    };
    let mut other = f
        .get_arguments()
        .unwrap_or_default()
        .into_iter()
        .find(|p| differs(*p));
    root.visit_children(|d, _| {
        if other.is_none() && differs(d) {
            other = Some(d);
        }
        if other.is_some() {
            return EntityVisitResult::Break;
        }
        match d.get_kind() {
            // Names inside a function are out of a contract's sight.
            EntityKind::FunctionDecl
            | EntityKind::Method
            | EntityKind::Constructor
            | EntityKind::Destructor
            | EntityKind::ConversionFunction => EntityVisitResult::Continue,
            EntityKind::FunctionTemplate => {
                let parameters = d.get_children().into_iter().filter(|p| {
                    matches!(
                        p.get_kind(),
                        EntityKind::TemplateTypeParameter
                            | EntityKind::NonTypeTemplateParameter
                            | EntityKind::TemplateTemplateParameter
                    )
                });
                other = parameters.into_iter().find(|p| differs(*p));
                EntityVisitResult::Continue
            }
            _ => EntityVisitResult::Recurse,
        }
    });
    match other.and_then(|d| d.get_name()) {
        Some(name) => bail!("the program gives {name} in a contract another meaning"),
        None => Ok(()),
    }
}

pub fn inline(
    clang: &frontend::Reader,
    target: &frontend::Translation,
    rules: &[String],
) -> Result<Rule> {
    let source = &target.code;
    let inputs = &target.inputs;
    let standard = &target.standard;
    let output_signed = target.output_signed;
    let state = !target.updates.is_empty();
    let paths = inputs.iter().map(|p| p.path.clone()).collect::<Vec<_>>();
    let mut params = Vec::new();
    let mut aliases = Vec::new();
    let mut arrays = std::collections::BTreeMap::<String, (&str, Vec<String>)>::new();
    for (i, path) in paths.iter().enumerate() {
        ensure!(
            !["lox_input_", "lox_final_", "lox_field_"]
                .iter()
                .any(|own| path.contains(own)),
            "reserved contract alias"
        );
        let alias = format!("lox_input_{i}");
        if standard
            .iter()
            .any(|s| (s.first..s.first + s.count).contains(&i))
        {
            params.push(alias);
            continue;
        }
        if let Some(member) = path.strip_prefix("this->") {
            if state {
                // Explicit this-> paths leave a same-named parameter unambiguous.
                params.push(alias);
                continue;
            }
            ensure!(
                !target.formals.iter().any(|param| param == member),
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
        } else if let Some((object, member, access)) = path
            .split_once('.')
            .map(|(p, m)| (p, m, r"\."))
            .or_else(|| path.split_once("->").map(|(p, m)| (p, m, "->")))
        {
            let pattern = Regex::new(&format!(
                r"\b{}\s*{access}\s*{}\b",
                regex::escape(object),
                regex::escape(member)
            ))?;
            aliases.push((pattern, alias.clone()));
            params.push(alias);
        } else if let Some(pointer) = path.strip_prefix('*') {
            // A product cannot have a pointer as its operand.
            let pattern = Regex::new(&format!(r"\*\s*{}\b", regex::escape(pointer)))?;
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
    let mut safe = false;
    let receiver = Regex::new(r"\bthis[ \t]*->[ \t]*([A-Za-z_]\w*)")?;
    let old = Regex::new(r"\bold\s*\(\s*this\s*->\s*([A-Za-z_]\w*)\s*\)")?;
    let entry = Regex::new(r"\bold\s*\(\s*([A-Za-z_]\w*)\s*\)")?;
    let member = Regex::new(r"(?:\.|->)\s*[A-Za-z_]\w*")?;
    for line in rules {
        ensure!(!line.contains("lox_head_"), "reserved loop state name");
        if line.starts_with("invariant ")
            || line.starts_with("decreases ")
            || line.starts_with("concurrent ")
        {
            continue;
        }
        if state {
            checked_expression(line)?;
        }
        for field in receiver.captures_iter(line) {
            ensure!(
                paths.contains(&format!("this->{}", &field[1])),
                "contract reads an unavailable field"
            );
        }
        ensure!(
            !["lox_input_", "lox_final_", "lox_field_"]
                .iter()
                .any(|own| line.contains(own)),
            "reserved contract alias"
        );
        // A reader takes a plain name in a postcondition as the value after
        // the call, which this logic does not have.
        let ensures = line.starts_with("ensures ");
        let plain = entry.replace_all(line, |caps: &regex::Captures<'_>| {
            if ensures && target.formals.contains(&caps[1].to_owned()) {
                " ".into()
            } else {
                caps[0].to_owned()
            }
        });
        // `this->x` and `p.x` are not the parameter x.
        let free = member.replace_all(&plain, " ");
        let words = free.split(|c: char| c != '_' && !c.is_ascii_alphanumeric());
        if ensures
            && let Some(x) = words
                .into_iter()
                .find(|w| target.changed.iter().any(|x| x == w))
        {
            bail!("the body can change {x}, write old({x}) for its value before the call");
        }
        let line = &entry.replace_all(line, |caps: &regex::Captures<'_>| {
            if ensures && target.formals.contains(&caps[1].to_owned()) {
                format!("({})", &caps[1])
            } else {
                caps[0].to_owned()
            }
        });
        let mut line = if state {
            let post = line.starts_with("ensures ");
            let slot = |caps: &regex::Captures<'_>| {
                // Every this-> occurrence was checked above.
                paths
                    .iter()
                    .position(|name| name == &format!("this->{}", &caps[1]))
                    .expect("validated receiver field")
            };
            ensure!(
                post || !old.is_match(line),
                "old is only valid in a postcondition"
            );
            let line = old.replace_all(line, |caps: &regex::Captures<'_>| {
                format!("lox_input_{}", slot(caps))
            });
            receiver
                .replace_all(&line, |caps: &regex::Captures<'_>| {
                    let i = slot(caps);
                    if post && target.updates.iter().any(|(j, _)| i == *j) {
                        format!("lox_final_{i}")
                    } else {
                        format!("lox_input_{i}")
                    }
                })
                .into_owned()
        } else {
            // Without `this->` a field could complete the path of a parameter.
            receiver.replace_all(line, "lox_field_$1").into_owned()
        };
        for (pattern, alias) in &aliases {
            line = pattern.replace_all(&line, alias).into_owned();
        }
        line = line.replace("lox_field_", "");
        if line == "safe" {
            ensure!(!safe, "duplicate safety request");
            safe = true;
        } else if let Some(x) = line.strip_prefix("requires ") {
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
        usize::from(returns.is_some()) + usize::from(!post.is_empty()) + usize::from(safe) == 1,
        "supply one returns clause, one or more ensures clauses, or safe"
    );
    ensure!(
        !state || safe || !post.is_empty(),
        "receiver writes require ensures or safe"
    );
    ensure!(
        !target.output_void || safe || state,
        "void requires a safety assessment or receiver writes"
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
    if safe {
        // A safety-only theorem checks evaluated operations under the
        // input guard. It contains no equality about the return value.
        let condition = if pre.is_empty() {
            "true".into()
        } else {
            pre.join(" && ")
        };
        cpp.push_str(&format!(
            "bool valid({sig}) {{ {locals}return {condition}; }}\n"
        ));
        let check = clang
            .parse(&cpp, |root, _| {
                let mut terms = frontend::select(root, &["valid".into()])?;
                Ok(terms.remove(0))
            })
            .context("invalid safety assumption")?;
        ensure!(
            check.code.inputs == source.inputs
                && check
                    .inputs
                    .iter()
                    .zip(inputs)
                    .all(|(a, b)| a.signed == b.signed),
            "safety guard and function disagree on the input shape"
        );
        let valid = check.into_total()?;
        return Ok(Rule {
            spec: word::model(std::slice::from_ref(&valid)),
            guard: (!pre.is_empty()).then(|| valid.body.clone()),
            definitions: vec![valid],
            outputs: vec![],
            safety: vec![],
            actual: Expr::lit(1, 1),
            expected: Expr::lit(1, 1),
            kind: Kind::Safety,
        });
    }
    let mut outputs = vec![];
    if let Some(x) = &returns {
        cpp.push_str(&format!(
            "{ret} contract({sig}) {{ {locals}return ({x}); }}\n"
        ));
    } else {
        let mut arguments = vec![];
        if !sig.is_empty() {
            arguments.push(sig.clone());
        }
        if !target.output_void {
            arguments.push(format!("{ret} result"));
            outputs.push(source.clone());
        }
        for (slot, body) in &target.updates {
            let t = &inputs[*slot];
            let ty = ctype(t.bits, t.signed);
            arguments.push(format!("{ty} lox_final_{slot}"));
            outputs.push(Function {
                name: format!("updated_{slot}"),
                inputs: source.inputs.clone(),
                body: body.clone(),
                location: source.location.clone(),
            });
        }
        cpp.push_str(&format!(
            "bool contract({}) {{ {locals}return {}; }}\n",
            arguments.join(", "),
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
    let mut terms = clang
        .parse(&cpp, |root, _| frontend::select(root, &targets))
        .context("invalid rule")?;
    let spec = terms.remove(0);
    if let Some(why) = spec.obligations.iter().find_map(|o| o.outside()) {
        bail!("invalid rule: {why}");
    }
    ensure!(
        spec.inputs.len() == inputs.len() + outputs.len()
            && spec
                .inputs
                .iter()
                .skip(inputs.len())
                .zip(&outputs)
                .all(|(p, f)| p.bits == f.body.bits)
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
    args.extend(outputs.iter().map(|f| f.body.clone()));
    for check in &mut safety {
        check.condition = check.condition.substitute(&args);
        check.description = format!("contract: {}", check.description);
    }
    let mut is_post = returns.is_none();
    if is_post
        && !state
        && let Term::App(op, xs) = &rule.body.term
        && op == &format!("eq{}", source.body.bits)
        && xs.len() == 2
        && xs[0].term == Term::Arg(n)
        && !mentions(&xs[1], n)
    {
        rule.body = xs[1].clone();
        rule.inputs.pop();
        outputs.clear();
        is_post = false;
    }
    let (actual, expected) = if is_post {
        ensure!(
            (n..args.len()).any(|index| mentions(&rule.body, index)),
            "ensures must mention a result or final field"
        );
        (rule.body.substitute(&args), Expr::lit(1, 1))
    } else {
        (source.body.clone(), rule.body.clone())
    };
    rule.name = source.name.clone();
    defs.push(rule);
    Ok(Rule {
        spec: word::model(&defs),
        definitions: defs,
        outputs,
        safety,
        actual,
        expected,
        guard,
        kind: if is_post {
            Kind::Postcondition
        } else {
            Kind::Equality
        },
    })
}
