//! Turn a guarded C++ definedness/result claim into a closed AnTT project.
//! The proof checks against Code and Spec, independently of the circuit.
//! The decision diagram is only used to find a proof term or a witness.
use crate::{
    circuit::{Circuit, Id, OFF, ON},
    frontend::Obligation,
    rules::Rule,
};
use anyhow::{Result, bail, ensure};
use lox::{
    ir::{Expr, Function, Term},
    word,
};
use std::{fs, path::Path};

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
                    "lt" => {
                        let mut rest = OFF;
                        for (&x, &y) in a.iter().zip(b()) {
                            let low = self.sel(y, rest, ON);
                            let high = self.sel(y, OFF, rest);
                            rest = self.sel(x, low, high);
                        }
                        vec![rest]
                    }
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

pub struct Reduction {
    pub nodes: usize,
    pub steps: usize,
    pub counterexample: Option<Vec<u64>>,
}

pub fn reduce(
    dir: &Path,
    f: &Function,
    rule: &Rule,
    checks: &[Obligation],
    exit: Option<&Expr>,
) -> Result<Reduction> {
    let safe = checks
        .iter()
        .fold(Expr::lit(1, 1), |ok, o| ok.both(o.condition.clone()));
    let args = word::params(f, false);
    let params = word::params(f, true);
    let name = &f.name;
    let mut defined = f.clone();
    defined.name = format!("safe_{name}");
    defined.body = safe.clone();
    let mut models = vec![f.clone(), defined];
    let identical = !rule.post && rule.actual == rule.expected;
    let mut bit = safe;
    let mut claim = format!("Code.safe_{name} {args}");
    if !identical {
        let (mut eq, mut text) = if rule.post {
            (
                rule.actual.clone(),
                format!("Spec.{name} {args} (Code.{name} {args})"),
            )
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
    let typ = if identical {
        format!(
            "(Word.Same ({claim}) Word.on) × (Word.Same (Code.{name} {args}) (Spec.{name} {args}))"
        )
    } else {
        format!("Word.Same ({claim}) Word.on")
    };
    let goals = format!(
        "use lox.Code\nuse lox.Spec\nuse lox.Word\nfrom lox.Word use Bit, W8, W16, W32, W64\n\nabbrev pub Goal_{name} : Type 0\nGoal_{name} = {params} → {typ}\n"
    );
    let src = dir.join("src");
    fs::write(src.join("Code.antt"), word::circuit_model(&models))?;
    fs::write(
        src.join("Spec.antt"),
        word::circuit_model(&rule.definitions),
    )?;
    fs::write(src.join("Goals.antt"), goals)?;
    let mut info = Reduction {
        nodes: 0,
        steps: 0,
        counterexample: None,
    };
    let term = if trivial {
        format!("  assumeBit (Spec.valid {args})")
    } else {
        let mut circuit = Circuit::default();
        let [id] = circuit.bits(&bit)?[..] else {
            bail!("not a proposition")
        };
        let proof = circuit.certify(id, f.inputs.len())?;
        info.nodes = proof.nodes;
        info.steps = proof.steps;
        match proof.answer {
            Ok(script) => script,
            Err(xs) => {
                info.counterexample = Some(xs);
                return Ok(info);
            }
        }
    };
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
