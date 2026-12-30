//! Turn a guarded C++ definedness/result claim into a closed AnTT project.
//! The proof checks against Code and Spec, independently of the circuit.
//! The decision diagram is only used to find a proof term or a witness.
use crate::{
    circuit::{Circuit, Hints, Id, OFF, ON},
    rules::{Kind, Rule},
};
use anyhow::{Result, bail, ensure};
use lox::{
    evaluate,
    ir::{Expr, Function, Term, ty},
    word,
};
use std::{collections::BTreeSet, fs, path::Path};

impl Circuit {
    fn any(&mut self, v: &[Id]) -> Id {
        if let [x] = v {
            return *x;
        }
        let (a, b) = v.split_at(v.len() / 2);
        let a = self.any(a);
        let b = self.any(b);
        self.or(a, b)
    }

    fn sum(&mut self, a: &[Id], b: &[Id], sub: bool) -> Vec<Id> {
        let mut carry = usize::from(sub);
        a.iter()
            .zip(b)
            .map(|(&x, &y)| {
                let y = if sub { self.inv(y) } else { y };
                let xy = self.xor(x, y);
                let result = self.xor(xy, carry);
                let p = self.and(x, y);
                let q = self.and(xy, carry);
                carry = self.or(p, q);
                result
            })
            .collect()
    }

    fn less(&mut self, a: &[Id], b: &[Id]) -> Id {
        let mut rest = OFF;
        for (&x, &y) in a.iter().zip(b) {
            let low = self.sel(y, rest, ON);
            let high = self.sel(y, OFF, rest);
            rest = self.sel(x, low, high);
        }
        rest
    }

    // Match productN_M's balanced tree of shifted partial products. A gate
    // is discarded only when the selector is definitionally on or off.
    fn product(&mut self, a: &[Id], b: &[Id]) -> Vec<Id> {
        if let [y] = b {
            return a.iter().map(|&x| self.sel(*y, OFF, x)).collect();
        }
        let half = b.len() / 2;
        let lo = self.product(a, &b[..half]);
        let mut hi = self.product(a, &b[half..]);
        hi.rotate_right(half);
        hi[..half].fill(OFF);
        self.sum(&lo, &hi, false)
    }

    // Consume the dividend from most to least significant bit. The
    // restoring divider is total as a word circuit. C++ has an additional
    // nonzero and signed representability obligation at every live use.
    fn divide(&mut self, a: &[Id], b: &[Id], remainder: bool) -> Vec<Id> {
        let mut r = vec![OFF; a.len()];
        let mut q = vec![OFF; a.len()];
        for (i, &bit) in a.iter().enumerate().rev() {
            r.rotate_right(1);
            r[0] = self.or(OFF, bit);
            let small = self.less(&r, b);
            let diff = self.sum(&r, b, true);
            for (x, d) in r.iter_mut().zip(diff) {
                *x = self.sel(small, d, *x);
            }
            let take = self.inv(small);
            q[i] = self.or(OFF, take);
        }
        if remainder { r } else { q }
    }

    fn bits(&mut self, x: &Expr) -> Result<Vec<Id>> {
        ensure!(self.size() < 150_000, "circuit exceeds budget");
        let width = usize::from(x.bits);
        let bits = match &x.term {
            Term::Arg(i) => self.input(u8::try_from(*i)?, x.bits),
            Term::Const(v) => (0..width).map(|i| ((v >> i) & 1) as usize).collect(),
            Term::Slice(i, arg) => self.bits(arg)?[usize::from(*i)..][..width].to_vec(),
            Term::Pair(a, b) => [self.bits(a)?, self.bits(b)?].concat(),
            Term::App(op, args) => {
                let vs = args
                    .iter()
                    .map(|a| self.bits(a))
                    .collect::<Result<Vec<_>>>()?;
                let a = &vs[0];
                let b = || &vs[1];
                match op.trim_end_matches(|c: char| c.is_ascii_digit()) {
                    "choose" => b()
                        .iter()
                        .zip(&vs[2])
                        .map(|(&y, &n)| self.sel(a[0], n, y))
                        .collect(),
                    "and" => a.iter().zip(b()).map(|(&x, &y)| self.and(x, y)).collect(),
                    "or" => a.iter().zip(b()).map(|(&x, &y)| self.or(x, y)).collect(),
                    "xor" => a.iter().zip(b()).map(|(&x, &y)| self.xor(x, y)).collect(),
                    "inv" => a.iter().map(|&x| self.inv(x)).collect(),
                    "nz" => vec![self.any(a)],
                    "fitsSum" | "fitsDifference" => {
                        let signs = if op == "fitsSum" {
                            a[0]
                        } else {
                            self.inv(a[0])
                        };
                        let kept = self.inv(b()[0]);
                        vec![self.or(signs, kept)]
                    }
                    "validQuotient" => {
                        let higher = self.inv(b()[0]);
                        let usual = self.inv(vs[2][0]);
                        let representable = self.or(higher, usual);
                        vec![self.and(a[0], representable)]
                    }
                    "validAccess" | "validDelete" => {
                        let left = self.and(a[0], b()[0]);
                        vec![self.and(left, vs[2][0])]
                    }
                    "afterDelete" => {
                        let keep = self.inv(b()[0]);
                        vec![self.and(a[0], keep)]
                    }
                    "eq" => {
                        let delta = a
                            .iter()
                            .zip(b())
                            .map(|(&x, &y)| self.xor(x, y))
                            .collect::<Vec<_>>();
                        let diff = self.any(&delta);
                        vec![self.inv(diff)]
                    }
                    "lt" => vec![self.less(a, b())],
                    "mul" => self.product(a, b()),
                    "udiv" => self.divide(a, b(), false),
                    "urem" => self.divide(a, b(), true),
                    "add" => self.sum(a, b(), false),
                    "sub" => self.sum(a, b(), true),
                    "msb" => vec![a[a.len() - 1]],
                    "sx" => {
                        let mut v = a.clone();
                        v.resize(width, a[a.len() - 1]);
                        v
                    }
                    "wide" | "low" | "zx" => {
                        let mut v = a.clone();
                        v.resize(width, OFF);
                        v
                    }
                    "vshl" | "vshr" => {
                        let mut v = a.clone();
                        let mut k = 1;
                        for &bit in b() {
                            if k >= width {
                                break;
                            }
                            let prev = v.clone();
                            for i in 0..width {
                                let shifted = if op.starts_with("vshl") {
                                    if i < k { OFF } else { prev[i - k] }
                                } else if i + k >= width {
                                    OFF
                                } else {
                                    prev[i + k]
                                };
                                v[i] = self.sel(bit, prev[i], shifted);
                            }
                            k *= 2;
                        }
                        v
                    }
                    "join" => [a.clone(), b().clone()].concat(),
                    _ => {
                        let Some((op, k)) = op.split_once('_') else {
                            bail!("no bit reduction for {op}")
                        };
                        let k = k.parse::<usize>()?;
                        ensure!(k < width && width == a.len(), "invalid shift");
                        if op.starts_with("shr") {
                            [a[k..].to_vec(), vec![OFF; k]].concat()
                        } else if op.starts_with("shl") {
                            [vec![OFF; k], a[..width - k].to_vec()].concat()
                        } else {
                            bail!("no bit reduction for {op}")
                        }
                    }
                }
            }
        };
        ensure!(
            bits.len() == width && width.is_power_of_two(),
            "bit width mismatch"
        );
        Ok(bits)
    }
}

/// How the arguments of a claim depend on each other.
struct Relations {
    /// Arguments with the same label meet in an operation on words. A
    /// diagram should read them side by side.
    group: Vec<usize>,
    /// The first one selects the second one, as an index, a shift count or
    /// the value of a switch does. It should come first.
    selects: BTreeSet<(usize, usize)>,
}

/// The arguments that contribute bits to a value. A test or a shift count
/// only selects among them.
fn sources(x: &Expr, found: &mut BTreeSet<usize>) {
    match &x.term {
        Term::Arg(i) => drop(found.insert(*i)),
        Term::App(op, xs) => {
            let data = match op.as_str() {
                "choose" => &xs[1..],
                op if op.starts_with("vsh") => &xs[..1],
                _ => &xs[..],
            };
            data.iter().for_each(|x| sources(x, found));
        }
        Term::Slice(_, x) => sources(x, found),
        Term::Pair(x, y) => [x, y].into_iter().for_each(|x| sources(x, found)),
        Term::Const(_) => (),
    }
}

impl Relations {
    fn join(&mut self, args: &BTreeSet<usize>) {
        let Some(first) = args.first().map(|a| self.group[*a]) else {
            return;
        };
        for a in args {
            let old = self.group[*a];
            for label in &mut self.group {
                if *label == old {
                    *label = first;
                }
            }
        }
    }

    fn visit(&mut self, x: &Expr) {
        let Term::App(op, xs) = &x.term else {
            match &x.term {
                Term::Slice(_, x) => self.visit(x),
                Term::Pair(x, y) => [x, y].into_iter().for_each(|x| self.visit(x)),
                _ => (),
            }
            return;
        };
        xs.iter().for_each(|x| self.visit(x));
        let mut data = BTreeSet::new();
        let by = match (op.as_str(), &xs[..]) {
            ("choose", [test, yes, _]) if yes.bits > 1 => {
                sources(x, &mut data);
                // An index is compared with one constant after another.
                match &test.term {
                    Term::App(op, sides) if op.starts_with("eq") => {
                        let known = |x: &&Expr| matches!(x.term, Term::Const(_));
                        (sides.iter().find(known)).and(sides.iter().find(|x| !known(x)))
                    }
                    _ => None,
                }
            }
            (op, [_, count]) if op.starts_with("vsh") => {
                sources(x, &mut data);
                Some(count)
            }
            (_, [first, ..]) if first.bits > 1 => {
                sources(x, &mut data);
                None
            }
            _ => None,
        };
        self.join(&data);
        let mut selecting = BTreeSet::new();
        if let Some(by) = by {
            sources(by, &mut selecting);
        }
        for a in &selecting {
            self.selects.extend(data.iter().map(|b| (*a, *b)));
        }
    }

    /// Selecting groups come first, and the first of a chain before the
    /// next one. All others share the last place.
    fn ranks(&self) -> Vec<u8> {
        let label = |(a, b): &(usize, usize)| (self.group[*a], self.group[*b]);
        let pairs = self.selects.iter().map(label);
        let pairs = pairs.filter(|(a, b)| a != b).collect::<BTreeSet<_>>();
        let mut ranks = vec![u8::MAX; self.group.len()];
        for (a, _) in &pairs {
            ranks[*a] = 0;
        }
        // A cycle has no first group, so the number of rounds is bounded.
        for _ in 0..8 {
            for (a, b) in &pairs {
                if ranks[*b] <= ranks[*a] {
                    ranks[*b] = ranks[*a] + 1;
                }
            }
        }
        self.group.iter().map(|g| ranks[*g]).collect()
    }
}

/// What the shape of a claim says about its arguments.
fn hints(x: &Expr, count: usize) -> Hints {
    let mut all = Relations {
        group: (0..count).collect(),
        selects: BTreeSet::new(),
    };
    all.visit(x);
    let ranks = all.ranks();
    let mut groups = vec![vec![]; count];
    for (a, label) in all.group.into_iter().enumerate() {
        groups[label].push(a);
    }
    groups.retain(|g| !g.is_empty());
    Hints { groups, ranks }
}

pub struct Reduction {
    pub nodes: usize,
    pub steps: usize,
    pub counterexample: Option<Vec<u64>>,
}

pub fn reduce(
    dir: &Path,
    f: &Function,
    rule: &Rule,
    safe: Expr,
    exit: Option<&Expr>,
    known: Option<Vec<u64>>,
) -> Result<Reduction> {
    let args = word::params(f, false);
    let params = word::quantifiers(f);
    let name = &f.name;
    let mut defined = f.clone();
    defined.name = format!("safe_{name}");
    defined.body = safe.clone();
    let mut models = vec![f.clone(), defined];
    let identical = rule.kind == Kind::Equality && rule.actual == rule.expected;
    let mut bit = safe;
    let mut claim = format!("Code.safe_{name} {args}");
    if !identical && rule.kind != Kind::Safety {
        let (mut eq, mut text) = if rule.kind == Kind::Postcondition {
            let mut post = format!("Spec.{name} {args}");
            for output in &rule.outputs {
                if output.name != f.name {
                    models.push(output.clone());
                }
                post.push_str(&format!(" (Code.{} {args})", output.name));
            }
            (rule.actual.clone(), post)
        } else {
            let op = format!("eq{}", f.body.bits);
            (
                Expr::app(1, &op, vec![rule.actual.clone(), rule.expected.clone()]),
                format!("Word.{op} (Code.{name} {args}) (Spec.{name} {args})"),
            )
        };
        if let Some(exit) = exit {
            let mut exits = f.clone();
            exits.name = format!("exit_{name}");
            exits.body = exit.clone();
            models.push(exits);
            eq = Expr::app(1, "choose", vec![exit.clone(), eq, Expr::lit(1, 1)]);
            text = format!("Word.choose (Code.exit_{name} {args}) ({text}) Word.on");
        }
        bit = Expr::app(1, "and1", vec![bit, eq]);
        claim = format!("Word.and1 ({claim}) ({text})");
    }
    let trivial = rule.guard.as_ref() == Some(&bit);
    if let Some(guard) = &rule.guard {
        bit = Expr::app(1, "choose", vec![guard.clone(), bit, Expr::lit(1, 1)]);
        claim = format!("Word.choose (Spec.valid {args}) ({claim}) Word.on");
    }
    let sig = f
        .inputs
        .iter()
        .map(|n| ty(*n))
        .chain([ty(1)])
        .collect::<Vec<_>>()
        .join(" → ");
    let proposition =
        format!("abbrev pub decision_{name} : {sig}\ndecision_{name} {args} = {claim}\n");
    let imports =
        "use lox.Code\nuse lox.Spec\nuse lox.Word\nfrom lox.Word use Bit, W8, W16, W32, W64";
    let src = dir.join("src");
    fs::write(src.join("Code.antt"), word::circuit_model(&models))?;
    if !rule.definitions.is_empty() {
        fs::write(
            src.join("Spec.antt"),
            word::circuit_model(&rule.definitions),
        )?;
    }
    let mut info = Reduction {
        nodes: 0,
        steps: 0,
        counterexample: None,
    };
    let answer = if let Some(xs) = known {
        Err(xs)
    } else if trivial {
        Ok(format!("  assumeBit (Spec.valid {args})"))
    } else {
        let mut circuit = Circuit::default();
        let [id] = circuit.bits(&bit)?[..] else {
            bail!("not a proposition")
        };
        let hints = hints(&bit, f.inputs.len());
        let proof = circuit.certify(id, f.inputs.len(), &hints)?;
        info.nodes = proof.nodes;
        info.steps = proof.steps;
        proof.answer
    };
    let term = match answer {
        Ok(script) => script,
        Err(xs) => {
            ensure!(
                xs.len() == f.inputs.len() && evaluate::run(&bit, &xs) == Some(0),
                "the proposed witness does not falsify this obligation"
            );
            // Keep the exact same decision as in a universal proof. Close it
            // with literals and ask both kernels to reduce it to false.
            let mut used = BTreeSet::new();
            let values = xs
                .iter()
                .zip(&f.inputs)
                .map(|(x, w)| word::render(&Expr::lit(*w, *x), &mut used))
                .collect::<Vec<_>>()
                .join(" ");
            let used = used
                .into_iter()
                .map(|s| format!(", {s}"))
                .collect::<String>();
            fs::write(
                src.join("Goals.antt"),
                format!(
                    "{imports}{used}\n\n{proposition}\nabbrev pub Goal_failure_{name} : Type 0\nGoal_failure_{name} = Word.Same (decision_{name} {values}) Word.off\n"
                ),
            )?;
            fs::write(
                src.join("Lib.antt"),
                format!(
                    "pub mod Word\npub mod Code\npub mod Spec\npub mod Goals\n\nchecked_failure_{name} : Goals.Goal_failure_{name}\nchecked_failure_{name} = Word.same\n"
                ),
            )?;
            info.counterexample = Some(xs);
            return Ok(info);
        }
    };
    let same = format!("Word.Same (decision_{name} {args}) Word.on");
    let typ = if identical {
        format!("({same}) × (Word.Same (Code.{name} {args}) (Spec.{name} {args}))")
    } else {
        same
    };
    fs::write(
        src.join("Goals.antt"),
        format!(
            "{imports}\n\n{proposition}\nabbrev pub Goal_{name} : Type 0\nGoal_{name} = {params}{typ}\n"
        ),
    )?;
    let term = if identical {
        format!("  (\n{term}, same)")
    } else {
        term
    };
    fs::write(
        src.join("Proof.antt"),
        format!(
            "use lox.Goals\nuse lox.Spec\n{}\npub proof_{name} : Goals.Goal_{name}\nproof_{name} {args} =\n{term}\n",
            include_str!("Decision.antt")
        ),
    )?;
    fs::write(
        src.join("Lib.antt"),
        format!(
            "pub mod Word\npub mod Code\npub mod Spec\npub mod Goals\npub mod Proof\n\nchecked_{name} : Goals.Goal_{name}\nchecked_{name} = Proof.proof_{name}\n"
        ),
    )?;
    Ok(info)
}

#[test]
fn restoring_and_multiplication_circuits_match_native_integers() {
    for width in [8, 32, 64] {
        let mut c = Circuit::default();
        let a = c.input(0, width);
        let b = c.input(1, width);
        let product = c.product(&a, &b);
        let quotient = c.divide(&a, &b, false);
        let remainder = c.divide(&a, &b, true);
        let mask = lox::ir::mask(width);
        let cases = if width == 8 {
            (0..=mask).collect()
        } else {
            vec![
                0,
                1,
                2,
                3,
                7,
                71,
                mask / 2,
                mask / 2 + 1,
                mask / 2 + 2,
                mask - 1,
                mask,
                0x9f58714465d283fb & mask,
            ]
        };
        for &x in &cases {
            for &y in &cases {
                let values = c.simulate(&[x, y]);
                let value = |word: &[Id]| {
                    word.iter()
                        .enumerate()
                        .fold(0u64, |v, (i, &id)| v | (u64::from(values[id]) << i))
                };
                assert_eq!(value(&product), x.wrapping_mul(y) & mask);
                assert_eq!(value(&quotient), x.checked_div(y).unwrap_or(mask));
                assert_eq!(value(&remainder), x.checked_rem(y).unwrap_or(x));
            }
        }
    }
}
