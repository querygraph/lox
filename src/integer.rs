//! Integer operations after the C++ integral promotions. A value is a
//! little-endian word. The safety bit is a separate proof obligation,
//! including for operations whose value is eventually discarded.
use crate::ir::{Expr, Term, mask};
use crate::ops;

pub struct Checked {
    pub value: Expr,
    pub condition: Option<Expr>,
    pub reason: &'static str,
}

fn total(value: Expr) -> Checked {
    Checked {
        value,
        condition: None,
        reason: "",
    }
}

fn checked(value: Expr, ok: Expr, reason: &'static str) -> Checked {
    Checked {
        value,
        condition: Some(ok),
        reason,
    }
}

fn op(bits: u8, name: &str, x: Expr, y: Expr) -> Expr {
    Expr::app(bits, &format!("{name}{}", x.bits), vec![x, y])
}

fn high(x: Expr) -> Expr {
    if let Term::Const(v) = x.term {
        return Expr::lit(1, v >> (x.bits - 1));
    }
    Expr::app(1, &format!("msb{}", x.bits), vec![x])
}

fn neg(x: Expr) -> Expr {
    let n = x.bits;
    if let Term::Const(v) = x.term {
        return Expr::lit(n, 0u64.wrapping_sub(v));
    }
    op(n, "sub", Expr::lit(n, 0), x)
}

fn magnitude(x: Expr) -> Expr {
    Expr::branch(high(x.clone()), neg(x.clone()), x)
}

pub fn cast(n: u8, signed_source: bool, mut x: Expr) -> Expr {
    if x.bits == n || n == 1 || x.bits == 1 {
        return ops::convert(n, x);
    }
    if let Term::Const(v) = x.term {
        let extend = signed_source && n > x.bits && (v >> (x.bits - 1)) == 1;
        return Expr::lit(n, if extend { v | !mask(x.bits) } else { v });
    }
    while x.bits > n {
        let w = x.bits / 2;
        let name = if w == 32 {
            "low".to_string()
        } else {
            format!("low{w}")
        };
        x = Expr::app(w, &name, vec![x]);
    }
    while x.bits < n {
        let w = x.bits;
        let name = if signed_source {
            format!("sx{w}")
        } else if w == 32 {
            "wide".to_string()
        } else {
            format!("zx{w}")
        };
        x = Expr::app(w * 2, &name, vec![x]);
    }
    x
}

fn shift(name: &str, x: Expr, k: Expr, signed: bool) -> Result<Checked, String> {
    let w = x.bits;
    let ok = op(1, "lt", k.clone(), Expr::lit(k.bits, u64::from(w)));
    let direction = if name == "<<" { "vshl" } else { "vshr" };
    let logical = |a: Expr| -> Result<Expr, String> {
        if let Term::Const(v) = k.term {
            ops::binary(name, w, a, Expr::lit(32, v & u64::from(w - 1)))
        } else {
            Ok(op(w, direction, a, cast(w, false, k.clone())))
        }
    };
    let value = if signed && name == ">>" {
        let inv = |a: Expr| Expr::app(w, &format!("inv{w}"), vec![a]);
        Expr::branch(high(x.clone()), inv(logical(inv(x.clone()))?), logical(x)?)
    } else {
        logical(x)?
    };
    Ok(checked(
        value,
        ok,
        "shift count must be nonnegative and below the promoted width",
    ))
}

fn divide(name: &str, x: Expr, y: Expr, signed: bool) -> Checked {
    let n = x.bits;
    let nonzero = Expr::app(1, &format!("nz{n}"), vec![y.clone()]);
    let kind = if name == "/" { "udiv" } else { "urem" };
    if !signed {
        let result =
            ops::binary(name, n, x.clone(), y.clone()).unwrap_or_else(|_| op(n, kind, x, y));
        return checked(result, nonzero, "divisor must be nonzero");
    }
    let min = op(1, "eq", x.clone(), Expr::lit(n, 1u64 << (n - 1)));
    let minus_one = op(1, "eq", y.clone(), Expr::lit(n, mask(n)));
    let ok = Expr::app(1, "validQuotient", vec![nonzero, min, minus_one]);
    let negative = if name == "/" {
        op(1, "xor", high(x.clone()), high(y.clone()))
    } else {
        high(x.clone())
    };
    let mag = op(n, kind, magnitude(x), magnitude(y));
    let value = Expr::branch(negative, neg(mag.clone()), mag);
    checked(
        value,
        ok,
        "signed division needs a nonzero divisor and a representable quotient",
    )
}

fn product_ok(x: Expr, y: Expr) -> Expr {
    let n = x.bits;
    let limit = 1u64 << (n - 1);
    let sign = op(1, "xor", high(x.clone()), high(y.clone()));
    let a = magnitude(x);
    let b = magnitude(y);
    // Avoid multiplying in the check itself. A zero factor always fits.
    let bound = if let Term::Const(k) = b.term {
        if k == 0 {
            return Expr::lit(1, 1);
        }
        Expr::branch(sign, Expr::lit(n, limit / k), Expr::lit(n, (limit - 1) / k))
    } else {
        let max = Expr::branch(sign, Expr::lit(n, limit), Expr::lit(n, limit - 1));
        // The total unsigned divide primitive returns all ones at zero.
        op(n, "udiv", max, b)
    };
    op(1, "lt", bound, a).not_bit()
}

pub fn apply(name: &str, n: u8, x: Expr, y: Expr, signed: bool) -> Result<Checked, String> {
    let w = x.bits;
    if matches!(name, "<<" | ">>") {
        if !matches!(w, 32 | 64) || n != w || !matches!(y.bits, 32 | 64) {
            return Err("shift operands need integral promotion".into());
        }
        return shift(name, x, y, signed);
    }
    if x.bits != y.bits {
        return Err("unmatched promoted operands".into());
    }
    if matches!(name, "/" | "%") && n == w && matches!(w, 32 | 64) {
        return Ok(divide(name, x, y, signed));
    }
    if signed && matches!(name, "<" | ">" | "<=" | ">=") {
        let transpose = |a: Expr| op(w, "xor", a, Expr::lit(w, 1u64 << (w - 1)));
        return ops::binary(name, n, transpose(x), transpose(y)).map(total);
    }
    let value = ops::binary(name, n, x.clone(), y.clone())?;
    if signed && matches!(name, "+" | "-") {
        let a = high(x);
        let b = high(y);
        let different = op(1, "xor", a.clone(), b);
        let changed = op(1, "xor", a, high(value.clone()));
        let test = if name == "+" {
            "fitsSum"
        } else {
            "fitsDifference"
        };
        let ok = Expr::app(1, test, vec![different, changed]);
        return Ok(checked(
            value,
            ok,
            "signed addition or subtraction must be representable",
        ));
    }
    if signed && name == "*" {
        return Ok(checked(
            value,
            product_ok(x, y),
            "signed multiplication must be representable",
        ));
    }
    Ok(total(value))
}

/// Is bit `i` set?
fn bit(x: &Expr, i: u8) -> Expr {
    let n = x.bits;
    let set = op(n, "and", x.clone(), Expr::lit(n, 1u64 << i));
    Expr::app(1, &format!("nz{n}"), vec![set])
}

/// Count the zeros before the first one, from the high or from the low end.
/// The count of a zero is undefined.
pub fn zeros(x: Expr, leading: bool) -> Checked {
    let n = x.bits;
    let mut count = Expr::lit(32, u64::from(n - 1));
    for k in (0..n - 1).rev() {
        let i = if leading { n - 1 - k } else { k };
        count = Expr::branch(bit(&x, i), Expr::lit(32, u64::from(k)), count);
    }
    let some = Expr::app(1, &format!("nz{n}"), vec![x]);
    checked(count, some, "counting zeros needs a nonzero argument")
}

/// Count the ones.
pub fn ones(x: &Expr) -> Expr {
    let one = |i| Expr::branch(bit(x, i), Expr::lit(32, 1), Expr::lit(32, 0));
    let mut count = one(0);
    for i in 1..x.bits {
        count = op(32, "add", count, one(i));
    }
    count
}

/// Reverse the order of the bytes.
pub fn swap(x: &Expr) -> Result<Expr, String> {
    let n = x.bits;
    if !matches!(n, 32 | 64) {
        return Err("expected a word of four or eight bytes".into());
    }
    let shift = |name: &str, x: Expr, k: u8| ops::binary(name, n, x, Expr::lit(32, u64::from(k)));
    let mut result = shift("<<", x.clone(), n - 8)?;
    for i in 1..n / 8 {
        let byte = shift(">>", x.clone(), 8 * i)?;
        let byte = ops::binary("&", n, byte, Expr::lit(n, 0xff))?;
        result = ops::binary("|", n, result, shift("<<", byte, n - 8 - 8 * i)?)?;
    }
    Ok(result)
}
