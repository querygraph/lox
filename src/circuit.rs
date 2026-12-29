// Adapted from querygraph/rox, box-antt/src/circuit.rs, dac210f.
// Copyright 2026 Alexy Khrabrov. Apache-2.0, see ../LICENSE.
// Lox uses the same proof rules with its own input names, limits and Word library.
//! A certificate generator, outside the trust boundary of the AnTT theorem.
//! Each edge of the ordered decision diagram denotes an AnTT bit expression.
//! Each rewrite gets a path from the old expression to the new one. In particular,
//! *none* of this module's decisions (including variable order, merging equal
//! subgraphs, or deciding that a goal is true) need to be trusted by the kernels.
use anyhow::{Result, ensure};
use std::collections::HashMap;
use std::fmt::Write;

pub type Id = usize;
pub const OFF: Id = 0;
pub const ON: Id = 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Input {
    bit: u8, // Interleave operands. Comparisons usually want the high end first.
    arg: u8,
    width: u8,
}

impl Input {
    fn name(self) -> String {
        let mut name = format!("arg{}", self.arg);
        let mut width = self.width;
        while width > 1 {
            width /= 2;
            name.push_str(if self.bit & width == 0 { ".0" } else { ".1" });
        }
        name
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Gate {
    Input(Input),
    Select([Id; 3]),
}

#[derive(Default)]
pub struct Circuit {
    gates: Vec<Gate>,
    interned: HashMap<Gate, Id>,
}

impl Circuit {
    pub fn size(&self) -> usize {
        self.gates.len()
    }

    fn add(&mut self, gate: Gate) -> Id {
        *self.interned.entry(gate).or_insert_with(|| {
            self.gates.push(gate);
            self.gates.len() + 1
        })
    }

    pub fn input(&mut self, arg: u8, width: u8) -> Vec<Id> {
        (0..width)
            .map(|bit| self.add(Gate::Input(Input { arg, width, bit })))
            .collect()
    }

    pub fn sel(&mut self, b: Id, l: Id, h: Id) -> Id {
        match b {
            OFF => l,
            ON => h,
            _ => self.add(Gate::Select([b, l, h])),
        }
    }

    pub fn inv(&mut self, x: Id) -> Id {
        self.sel(x, ON, OFF)
    }
    pub fn and(&mut self, x: Id, y: Id) -> Id {
        self.sel(y, OFF, x)
    }
    pub fn or(&mut self, x: Id, y: Id) -> Id {
        self.sel(y, x, ON)
    }
    pub fn xor(&mut self, x: Id, y: Id) -> Id {
        let e = self.inv(x);
        self.sel(y, x, e)
    }
    #[cfg(test)]
    pub fn eq(&mut self, x: Id, y: Id) -> Id {
        let e = self.inv(x);
        self.sel(y, e, x)
    }

    /// Produce a proof term of `Same goal on`, or exhibit a falsifying input.
    pub fn certify(&self, root: Id, nargs: usize) -> Result<Certificate> {
        let high = self.certify_order(root, nargs, true);
        if high
            .as_ref()
            .is_ok_and(|h| h.steps <= 250 || h.answer.is_err())
        {
            return high;
        }
        let low = self.certify_order(root, nargs, false);
        match (high, low) {
            (Ok(a), Ok(b)) if b.steps < a.steps => Ok(b),
            (Ok(a), _) => Ok(a),
            (_, Ok(b)) => Ok(b),
            (Err(_), Err(original)) => self
                .certify_fixed(root, nargs, true)
                .or_else(|_| self.certify_fixed(root, nargs, false))
                .map_err(|_| original),
        }
    }

    fn reachable(&self, root: Id) -> Vec<bool> {
        let mut used = vec![false; self.gates.len() + 2];
        used[root] = true;
        for (i, g) in self.gates.iter().enumerate().rev() {
            if used[i + 2]
                && let Gate::Select(a) = g
            {
                for x in a {
                    used[*x] = true;
                }
            }
        }
        used
    }

    fn name(&self, id: Id) -> String {
        if id <= ON {
            return term(id);
        }
        match self.gates[id - 2] {
            Gate::Input(input) => input.name(),
            Gate::Select(_) => format!("g{id}"),
        }
    }

    fn start(&self, root: Id, high: bool) -> Result<Diagram> {
        let used = self.reachable(root);
        let mut out = Diagram {
            high,
            ..Diagram::default()
        };
        // Share the definitions of the original gates across the proof of
        // a guard and the conditional proof of its body.
        for (i, gate) in self.gates.iter().enumerate() {
            let n = i + 2;
            if used[n]
                && let Gate::Select(args) = gate
            {
                let [c, l, h] = args.map(|a| self.name(a));
                writeln!(&mut out.script, "  let g{n} = sel {c} {l} {h} in")?;
            }
        }
        Ok(out)
    }

    fn emit(&self, root: Id, out: &mut Diagram, prefix: &str, fixed: &Fixed) -> Result<Id> {
        let used = self.reachable(root);
        let mut ids = vec![OFF; self.gates.len() + 2];
        ids[ON] = ON;
        for (i, gate) in self.gates.iter().enumerate() {
            let n = i + 2;
            if !used[n] {
                continue;
            }
            let (id, proof) = match *gate {
                Gate::Input(input) => fixed.get(&input).cloned().unwrap_or_else(|| {
                    (
                        out.node(input, [OFF, ON]),
                        format!("ident {}", input.name()),
                    )
                }),
                Gate::Select(args) => {
                    let [p, q, s] = args.map(|i| gate_proof(i, prefix));
                    let [c, l, h] = args.map(|i| self.name(i));
                    let (result, step) = out.reduce(args.map(|j| ids[j]))?;
                    (
                        result,
                        format!("progress {{c = {c}}} {{l = {l}}} {{h = {h}}} {p} {q} {s} {step}"),
                    )
                }
            };
            ids[n] = id;
            out.bind(&format!("{prefix}p{n}"), &proof)?;
        }
        Ok(ids[root])
    }

    fn certify_order(&self, root: Id, nargs: usize, high: bool) -> Result<Certificate> {
        let mut out = self.start(root, high)?;
        let result = self.emit(root, &mut out, "", &Fixed::new())?;
        out.answer(root, result, vec![0; nargs], "")
    }

    /// Some preconditions constrain input bits that would otherwise make
    /// intermediate results expensive. Derive those facts from the guard's
    /// diagram, then reuse them only under the guarded proof.
    fn certify_fixed(&self, root: Id, nargs: usize, high: bool) -> Result<Certificate> {
        let Some(Gate::Select([guard, ON, body])) =
            root.checked_sub(2).and_then(|i| self.gates.get(i)).copied()
        else {
            anyhow::bail!("expected a guarded decision")
        };
        let mut out = self.start(root, high)?;
        let diagram = self.emit(guard, &mut out, "pre", &Fixed::new())?;
        let mut values = vec![0; nargs];
        let fixed = out.assume(
            self.name(guard),
            gate_proof(guard, "pre"),
            diagram,
            self.name(body),
            &mut values,
        )?;
        let result = self.emit(body, &mut out, "", &fixed)?;
        out.answer(body, result, values, ")")
    }
}

type Fixed = HashMap<Input, (Id, String)>;

impl Diagram {
    fn assume(
        &mut self,
        expression: String,
        proof: String,
        mut next: Id,
        body: String,
        values: &mut [u64],
    ) -> Result<Fixed> {
        ensure!(next > ON, "no fixed input bits");
        writeln!(
            &mut self.script,
            "  guarded {expression} {} {body} {proof} (λ admitted.",
            term(next)
        )?;
        let mut fact = "admitted".to_string();
        let mut fixed = Fixed::new();
        while next > ON {
            let (x, pair) = self.nodes[next - 2];
            let (bit, rest, step) = match pair {
                [OFF, r] => (ON, r, "forceHigh"),
                [r, OFF] => (OFF, r, "forceLow"),
                _ => anyhow::bail!("guard does not just fix input bits"),
            };
            let bound = format!("bound{}", fixed.len());
            self.bind(
                &bound,
                &format!("{step} {} {} {fact}", x.name(), term(rest)),
            )?;
            fixed.insert(x, (bit, format!("{bound}.0")));
            values[x.arg as usize] |= (bit as u64) << x.bit;
            fact = format!("{bound}.1");
            next = rest;
        }
        ensure!(next == ON, "unsatisfied guard");
        Ok(fixed)
    }

    fn answer(
        mut self,
        root: Id,
        result: Id,
        mut values: Vec<u64>,
        suffix: &str,
    ) -> Result<Certificate> {
        let answer = if result == ON {
            self.script.push_str("  ");
            self.script.push_str(&gate_proof(root, ""));
            self.script.push_str(suffix);
            Ok(self.script)
        } else {
            let mut pos = result;
            while pos != OFF {
                let (input, [l, h]) = self.nodes[pos - 2];
                if l != ON {
                    pos = l;
                } else {
                    values[input.arg as usize] |= 1u64 << input.bit;
                    pos = h;
                }
            }
            Err(values)
        };
        Ok(Certificate {
            nodes: self.nodes.len(),
            steps: self.steps.len(),
            answer,
        })
    }
}

#[derive(Debug)]
pub struct Certificate {
    pub nodes: usize,
    pub steps: usize,
    pub answer: Result<String, Vec<u64>>,
}

fn gate_proof(i: Id, prefix: &str) -> String {
    match i {
        OFF => "(same {a = off})".into(),
        ON => "(same {a = on})".into(),
        _ => format!("{prefix}p{i}"),
    }
}

fn term(i: Id) -> String {
    match i {
        OFF => "off".into(),
        ON => "on".into(),
        _ => format!("d{i}"),
    }
}

#[derive(Default)]
struct Diagram {
    nodes: Vec<(Input, [Id; 2])>,
    shared: HashMap<(Input, [Id; 2]), Id>,
    steps: HashMap<[Id; 3], (Id, usize)>,
    script: String,
    bindings: usize,
    high: bool,
}

impl Diagram {
    fn bind(&mut self, name: &str, rhs: &str) -> Result<()> {
        self.bindings += 1;
        ensure!(
            self.bindings <= 48_000 && self.script.len() <= 8 * 1024 * 1024,
            "the decision diagram exceeded the proof budget"
        );
        writeln!(&mut self.script, "  let {name} = {rhs} in")?;
        Ok(())
    }

    fn node(&mut self, x: Input, pair: [Id; 2]) -> Id {
        if pair[0] == pair[1] {
            return pair[0];
        }
        *self.shared.entry((x, pair)).or_insert_with(|| {
            self.nodes.push((x, pair));
            let i = self.nodes.len() + 1;
            let [l, h] = pair.map(term);
            writeln!(&mut self.script, "  let d{i} = sel {} {l} {h} in", x.name()).unwrap();
            i
        })
    }

    fn top(&self, i: Id) -> Option<Input> {
        i.checked_sub(2).map(|j| self.nodes[j].0)
    }

    fn expand(&self, i: Id, x: Input) -> ([Id; 2], String) {
        if self.top(i) == Some(x) {
            let pair = self.nodes[i - 2].1;
            let [a, b] = pair.map(term);
            (pair, format!("(λ v. sel v {a} {b})"))
        } else {
            ([i, i], format!("(λ _. {})", term(i)))
        }
    }

    /// Apply a three-way select to already reduced operands. At every step split
    /// on the first bit read by *any* operand and specialize all three together.
    fn reduce(&mut self, args: [Id; 3]) -> Result<(Id, String)> {
        let [c, l, h] = args;
        if c <= ON {
            let r = if c == OFF { l } else { h };
            return Ok((r, format!("(same {{a = {}}})", term(r))));
        }
        if l == h {
            return Ok((l, format!("(merge {} {})", term(c), term(l))));
        }
        if l == OFF && h == ON {
            return Ok((c, format!("(branch {})", term(c))));
        }
        if let Some((id, i)) = self.steps.get(&args) {
            return Ok((*id, format!("s{i}")));
        }
        let x = args
            .into_iter()
            .filter_map(|a| self.top(a))
            .min_by_key(|x| (rats_layout::order(x.bit, self.high), x.arg))
            .unwrap();
        let expanded = args.map(|i| self.expand(i, x));
        let (a, p) = self.reduce(std::array::from_fn(|i| expanded[i].0[0]))?;
        let (b, q) = self.reduce(std::array::from_fn(|i| expanded[i].0[1]))?;
        let [f, g, h] = expanded.map(|(_, fun)| fun);
        let id = self.node(x, [a, b]);
        let proof = if a == b {
            format!("agree {f} {g} {h} {} {p} {q} {}", term(a), x.name())
        } else {
            format!(
                "split {f} {g} {h} {} {} {p} {q} {}",
                term(a),
                term(b),
                x.name()
            )
        };
        let index = self.steps.len();
        let name = format!("s{index}");
        self.bind(&name, &proof)?;
        self.steps.insert(args, (id, index));
        Ok((id, name))
    }
}
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn branches_and_independent_arguments() {
        let mut c = Circuit::default();
        let a = c.input(0, 1)[0];
        let b = c.input(1, 1)[0];
        let f = c.or(a, b);
        let g = c.or(b, a);
        let e = c.eq(f, g);
        let cert = c.certify(e, 2).unwrap();
        assert!(cert.answer.unwrap().contains("progress"));
        let n = c.eq(a, f);
        assert_eq!(c.certify(n, 2).unwrap().answer.unwrap_err(), vec![0, 1]);
    }
}
#[test]
fn diagrams_match_exhaustive_four_bit_tables() {
    let mut seed = 37u32;
    for _ in 0..200 {
        let mut c = Circuit::default();
        let mut entries = vec![(OFF, 0u16), (ON, u16::MAX)];
        for (index, table) in [0xaaaa, 0xcccc, 0xf0f0, 0xff00].into_iter().enumerate() {
            entries.push((c.input(index as u8, 1)[0], table));
        }
        for _ in 0..28 {
            let mut pick = || {
                seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
                entries[(seed >> 8) as usize % entries.len()]
            };
            let (b, bt) = pick();
            let (x, xt) = pick();
            let (y, yt) = pick();
            entries.push((c.sel(b, x, y), (!bt & xt) | (bt & yt)));
        }
        for &(id, table) in entries.iter().rev().take(4) {
            for high in [true, false] {
                let answer = c.certify_order(id, 4, high).unwrap().answer;
                match answer {
                    Ok(_) => assert_eq!(table, u16::MAX),
                    Err(vs) => {
                        let arg = vs.iter().enumerate().fold(0, |a, (i, b)| a | (b << i));
                        assert!(arg < 16);
                        assert_eq!((table >> arg) & 1, 0);
                    }
                }
            }
        }
    }
}

#[cfg(test)]
impl Circuit {
    /// Execute gates directly, bypassing diagram construction and proof search.
    pub fn simulate(&self, args: &[u64]) -> Vec<bool> {
        let mut values = vec![false, true];
        values.reserve(self.gates.len());
        for gate in &self.gates {
            values.push(match *gate {
                Gate::Input(input) => args[input.arg as usize] & (1 << input.bit) != 0,
                Gate::Select([b, l, h]) => values[if values[b] { h } else { l }],
            });
        }
        values
    }
}

#[test]
fn fixed_bits_reconstruct_admitted_witnesses_and_reject_nonuniform_guards() {
    for mask in 1..16 {
        for pattern in 0..16 {
            let mut circuit = Circuit::default();
            let bits = circuit.input(0, 4);
            let mut guard = ON;
            for (i, &x) in bits.iter().enumerate() {
                if mask & (1 << i) != 0 {
                    let value = if pattern & (1 << i) == 0 {
                        circuit.inv(x)
                    } else {
                        x
                    };
                    guard = circuit.and(guard, value);
                }
            }
            for (i, &x) in bits.iter().enumerate() {
                let test = circuit.sel(guard, ON, x);
                for high in [false, true] {
                    let answer = circuit.certify_fixed(test, 1, high).unwrap().answer;
                    match answer {
                        Ok(_) => assert_ne!(mask & pattern & (1 << i), 0),
                        Err(xs) => {
                            assert_eq!(xs[0] & mask, pattern & mask);
                            assert_eq!(xs[0] & (1 << i), 0);
                        }
                    }
                }
            }
            let either = circuit.or(bits[0], bits[1]);
            let other = circuit.sel(either, ON, bits[2]);
            assert!(circuit.certify_fixed(other, 1, true).is_err());
            assert!(circuit.certify(other, 1).unwrap().answer.is_err());
        }
    }
}

#[test]
#[ignore = "requires both AnTT kernels"]
fn closed_fixed_bit_evidence_cannot_be_swapped() {
    use crate::proof;
    let mut circuit = Circuit::default();
    let x = circuit.input(0, 1)[0];
    let y = circuit.input(1, 1)[0];
    let ny = circuit.inv(y);
    let guard = circuit.and(x, ny);
    let body = circuit.and(ny, x);
    let root = circuit.sel(guard, ON, body);
    let term = circuit
        .certify_fixed(root, 2, true)
        .unwrap()
        .answer
        .unwrap();
    assert!(term.contains("= forceLow ") && term.contains("= forceHigh "));
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path();
    proof::base(path, None).unwrap();
    let src = path.join("src/Lib.antt");
    // The independent statement is (x && !y) ==> (!y && x).
    std::fs::write(path.join("src/Goals.antt"),
        "from lox.Word use Bit, Same, choose, and1, inv1, on\nabbrev pub Goal_guard : Type 0\nGoal_guard = (x y : Bit) → Same (choose (and1 x (inv1 y)) (and1 (inv1 y) x) on) on\n"
    ).unwrap();
    let text = format!(
        "pub mod Word\npub mod Goals\n{}\nchecked_guard : Goals.Goal_guard\nchecked_guard arg0 arg1 =\n{term}\n",
        include_str!("Decision.antt")
    );
    let claims = ["lox.checked_guard".to_string()];
    std::fs::write(&src, &text).unwrap();
    if let Err(e) = proof::replay(path, &claims, 90) {
        panic!(
            "{e:#} {}",
            std::fs::read_to_string(path.join("kernels.log")).unwrap_or_default()
        );
    }
    std::fs::write(&src, text.replacen("= forceLow ", "= forceHigh ", 1)).unwrap();
    let err = proof::replay(path, &claims, 90).unwrap_err();
    assert!(err.is::<proof::Refused>(), "{err:#}");
}
