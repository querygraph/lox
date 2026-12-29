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
                "fitsSum" => u64::from(crate::definedness::fits_sum(a != 0, b()? != 0)),
                "fitsDifference" => {
                    u64::from(crate::definedness::fits_difference(a != 0, b()? != 0))
                }
                "validQuotient" => u64::from(crate::definedness::valid_quotient(
                    a != 0,
                    b()? != 0,
                    run(xs.get(2)?, args)? != 0,
                )),
                "validAccess" => u64::from(crate::lifetime::valid_access(
                    a != 0,
                    b()? != 0,
                    run(xs.get(2)?, args)? != 0,
                )),
                "validDelete" => u64::from(crate::lifetime::valid_delete(
                    a != 0,
                    b()? != 0,
                    run(xs.get(2)?, args)? != 0,
                )),
                "afterDelete" => u64::from(crate::lifetime::after_delete(a != 0, b()? != 0)),
                "or" => a | b()?,
                "and" => a & b()?,
                "xor" => a ^ b()?,
                "inv" => !a,
                "lt" => u64::from(a < b()?),
                "eq" => u64::from(a == b()?),
                "nz" => u64::from(a != 0),
                "low" | "wide" | "zx" => a,
                "sx" => {
                    let w = xs[0].bits;
                    if a >> (w - 1) == 1 { a | !mask(w) } else { a }
                }
                "msb" => a >> (xs[0].bits - 1),
                "vshl" => a << (b()? & (u64::from(e.bits) - 1)),
                "vshr" => a >> (b()? & (u64::from(e.bits) - 1)),
                "udiv" => a.checked_div(b()?).unwrap_or(u64::MAX),
                "urem" => a.checked_rem(b()?).unwrap_or(a),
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

/// Constants of a model and their neighbors, where its answer can change.
pub fn constants(e: &Expr, out: &mut BTreeSet<u64>) {
    match &e.term {
        Term::Const(c) => {
            out.insert(*c);
            out.insert(c.wrapping_add(1));
            out.insert(c.wrapping_sub(1));
        }
        Term::App(_, xs) => {
            for x in xs {
                constants(x, out);
            }
        }
        Term::Slice(_, x) => constants(x, out),
        Term::Pair(x, y) => {
            constants(x, out);
            constants(y, out);
        }
        _ => {}
    }
}

/// One step of a reproducible sequence. It never leaves a nonzero state
/// for zero.
pub fn next(mut state: u64) -> u64 {
    state ^= state << 13;
    state ^= state >> 7;
    state ^= state << 17;
    state
}

/// Turn a random word into an input. Independent random words rarely meet
/// a condition, so favor small values, the ends of the signed and unsigned
/// ranges, known constants and the neighbors of the previous input.
pub fn sample(random: u64, bits: u8, known: &[u64], previous: u64) -> u64 {
    let rest = random >> 3;
    let x = match random & 7 {
        0 => rest & 15,
        1 => rest & 63,
        2 => (mask(bits) >> 1).wrapping_add(rest & 3).wrapping_sub(1),
        3 => mask(bits).wrapping_sub(rest & 3),
        4 | 5 => {
            let i = rest.checked_rem(known.len() as u64).unwrap_or(0);
            known.get(i as usize).copied().unwrap_or(rest)
        }
        6 => previous.wrapping_add(rest & 3).wrapping_sub(1),
        _ => random.wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(32),
    };
    x & mask(bits)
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
        candidates.insert((1u64 << i) - 1);
    }
    constants(actual, &mut candidates);
    constants(expected, &mut candidates);
    if let Some(e) = guard {
        constants(e, &mut candidates);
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
    if widths.len() == 2 {
        let endpoints = |n: u8| {
            let min = 1u64 << (n - 1);
            [0, 1, 2, 3, min - 1, min, mask(n) - 1, mask(n)]
        };
        for x in endpoints(widths[0]) {
            for y in endpoints(widths[1]) {
                if let Some(bad) = check(&[x, y]) {
                    return Some(bad);
                }
            }
        }
    }
    let mut state = 0x6c75785f776f7264u64;
    for _ in 0..256 {
        let xs = widths
            .iter()
            .map(|n| {
                state = next(state);
                state & mask(*n)
            })
            .collect::<Vec<_>>();
        if let Some(bad) = check(&xs) {
            return Some(bad);
        }
    }
    None
}
