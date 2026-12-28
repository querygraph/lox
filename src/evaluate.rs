//! Concrete execution of the pure, total Word fragment for reproducible
//! counterexamples. Search failures carry no weight in a proof.
use crate::ir::{Expr, Term, mask};
use std::collections::BTreeSet;

pub fn run(e: &Expr, args: &[u64]) -> Option<u64> {
    let x = match &e.term {
        Term::Arg(i) => *args.get(*i)?,
        Term::Const(c) => *c,
        Term::Slice(low, a) => run(a, args)?.checked_shr(u32::from(*low))?,
        Term::Pair(a, b) => run(a, args)? | (run(b, args)? << a.bits),
        Term::App(op, xs) => {
            let a = run(xs.first()?, args)?;
            let b = || run(xs.get(1)?, args);
            match op.trim_end_matches(|c: char| c.is_ascii_digit()) {
                "choose" => run(xs.get(if a != 0 { 1 } else { 2 })?, args)?,
                "or" => a | b()?,
                "and" => a & b()?,
                "xor" => a ^ b()?,
                "inv" => !a,
                "lt" => u64::from(a < b()?),
                "eq" => u64::from(a == b()?),
                "nz" => u64::from(a != 0),
                "low" | "wide" => a,
                "add" => a.wrapping_add(b()?),
                "sub" => a.wrapping_sub(b()?),
                "mul" => a.wrapping_mul(b()?),
                "join" => a | (b()? << xs[0].bits),
                _ => {
                    let (dir, k) = op.split_once('_')?;
                    let k = k.parse::<u32>().ok()?;
                    if dir.starts_with("shl") {
                        a.checked_shl(k)?
                    } else if dir.starts_with("shr") {
                        a.checked_shr(k)?
                    } else {
                        return None;
                    }
                }
            }
        }
    };
    Some(x & mask(e.bits))
}

fn values(e: &Expr, out: &mut BTreeSet<u64>) {
    match &e.term {
        Term::Const(c) => {
            out.insert(*c);
            out.insert(c.wrapping_add(1));
            out.insert(c.wrapping_sub(1));
        }
        Term::App(_, xs) => {
            for x in xs {
                values(x, out);
            }
        }
        Term::Slice(_, x) => values(x, out),
        Term::Pair(x, y) => {
            values(x, out);
            values(y, out);
        }
        _ => {}
    }
}

pub fn witness(
    widths: &[u8],
    actual: &Expr,
    expected: &Expr,
    guard: Option<&Expr>,
) -> Option<(Vec<u64>, u64, u64)> {
    let mut candidates = BTreeSet::from([
        0,
        1,
        2,
        3,
        7,
        8,
        15,
        16,
        31,
        32,
        63,
        64,
        99,
        100,
        101,
        255,
        256,
        u32::MAX.into(),
        u64::MAX,
    ]);
    for i in 0..64 {
        candidates.insert(1 << i);
    }
    values(actual, &mut candidates);
    values(expected, &mut candidates);
    if let Some(e) = guard {
        values(e, &mut candidates);
    }
    let check = |xs: &[u64]| {
        if let Some(e) = guard
            && run(e, xs)? == 0
        {
            return None;
        }
        let a = run(actual, xs)?;
        let b = run(expected, xs)?;
        if a != b {
            Some((xs.to_vec(), a, b))
        } else {
            None
        }
    };
    for v in candidates {
        for i in 0..=widths.len() {
            let xs = widths
                .iter()
                .enumerate()
                .map(|(j, n)| {
                    if i == j || i == widths.len() {
                        v & mask(*n)
                    } else {
                        0
                    }
                })
                .collect::<Vec<_>>();
            if let Some(bad) = check(&xs) {
                return Some(bad);
            }
        }
    }
    let mut state = 0x6c75785f776f7264u64;
    for _ in 0..256 {
        let xs = widths
            .iter()
            .map(|n| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                state & mask(*n)
            })
            .collect::<Vec<_>>();
        if let Some(bad) = check(&xs) {
            return Some(bad);
        }
    }
    None
}
