//! Translate typed C++ conversions and binary operators. Clang has already
//! applied the integer promotions. The frontend keeps the path on
//! which each operand is evaluated for the separate safety checks.
use crate::ir::{Expr, Term};
use crate::layout::{shift_ok, word};

pub fn convert(n: u8, x: Expr) -> Expr {
    if x.bits == n {
        return x;
    }
    if let Term::Const(v) = x.term {
        return Expr::lit(n, if n == 1 { u64::from(v != 0) } else { v });
    }
    if n == 1 {
        return Expr::app(n, &format!("nz{}", x.bits), vec![x]);
    }
    if x.bits == 1 {
        return Expr::app(n, "choose", vec![x, Expr::lit(n, 1), Expr::lit(n, 0)]);
    }
    Expr::app(n, if n == 64 { "wide" } else { "low" }, vec![x])
}

pub fn binary(op: &str, n: u8, mut x: Expr, y: Expr) -> Result<Expr, String> {
    let w = x.bits;
    if matches!(op, "<<" | ">>") {
        let Term::Const(k) = y.term else {
            return Err("variable shift".into());
        };
        if n != w || !word(n) || !shift_ok(w, k) {
            return Err(format!("shift count {k} outside 0..{w}"));
        }
        let dir = if op == "<<" { "shl" } else { "shr" };
        let mut step = 1;
        while step < n {
            if k & u64::from(step) != 0 {
                x = Expr::app(n, &format!("{dir}{n}_{step}"), vec![x]);
            }
            step *= 2;
        }
        return Ok(x);
    }
    if w != y.bits {
        return Err(format!("inconsistent operands of {op}"));
    }
    if matches!(op, "/" | "%") && word(n) && w == n {
        let Term::Const(d) = y.term else {
            return Err("variable divisor requires a nonzero proof".into());
        };
        if d == 0 {
            return Err("division by zero".into());
        }
        if !d.is_power_of_two() {
            return Err("divisor is not a power of two".into());
        }
        return if op == "/" {
            binary(">>", n, x, Expr::lit(n, d.trailing_zeros().into()))
        } else {
            binary("&", n, x, Expr::lit(n, d - 1))
        };
    }
    if matches!(op, "<" | ">" | "<=" | ">=" | "==" | "!=") {
        if !word(w) || n != 1 {
            return Err("unsupported comparison".into());
        }
        let cmp = if matches!(op, "==" | "!=") {
            "eq"
        } else {
            "lt"
        };
        let args = if matches!(op, ">" | "<=") {
            vec![y, x]
        } else {
            vec![x, y]
        };
        let test = Expr::app(1, &format!("{cmp}{w}"), args);
        return Ok(if matches!(op, "<=" | ">=" | "!=") {
            Expr::app(1, "inv1", vec![test])
        } else {
            test
        });
    }
    let name = match op {
        "+" if word(n) => "add",
        "-" if word(n) => "sub",
        "*" if word(n) => "mul",
        "&" | "&&" => "and",
        "|" | "||" => "or",
        "^" => "xor",
        _ => return Err(format!("unsupported operator {op}")),
    };
    if w != n {
        return Err("unexpected operator width".into());
    }
    Ok(Expr::app(n, &format!("{name}{w}"), vec![x, y]))
}
