//! Compile the executable fragment of AnTT. Kernel replay compares the
//! original text with a new extraction from the generated FTLC unit.
use crate::ir::{Expr, Function, Term, mask};
use crate::layout::{shift_ok, word};

type Res<T> = Result<T, String>;

pub fn numeral(name: &str) -> Option<Expr> {
    let (ty, hex) = name.split_once('_')?;
    let n = match ty {
        "lit8" => 8,
        "lit16" => 16,
        "lit32" => 32,
        "lit64" => 64,
        _ => return None,
    };
    if !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    let v = u64::from_str_radix(hex, 16).ok()?;
    if v > mask(n) {
        return None;
    }
    Some(Expr::lit(n, v))
}

fn identifier(name: &str) -> bool {
    name.starts_with(|c: char| c.is_ascii_alphabetic())
        && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn join(lo: Expr, hi: Expr) -> Res<Expr> {
    if lo.bits != hi.bits || lo.bits > 32 {
        return Err("expected equal word halves of at most 32 bits".into());
    }
    let bits = 2 * lo.bits;
    if let (Term::Const(a), Term::Const(b)) = (&lo.term, &hi.term) {
        return Ok(Expr::lit(bits, *a | (*b << lo.bits)));
    }
    // Reassemble contiguous projections, including padding above the word.
    if let Term::Slice(start, source) = &lo.term {
        let end = start + lo.bits;
        if matches!(&hi.term,Term::Slice(i,x) if *i==end && x==source)
            || (hi.term == Term::Const(0) && end >= source.bits)
        {
            return Ok(Expr {
                bits,
                term: lo.term,
            });
        }
    }
    Ok(Expr {
        bits,
        term: Term::Pair(Box::new(lo), Box::new(hi)),
    })
}

fn apply(op: &str, args: Vec<Expr>, defs: &[Function]) -> Res<Expr> {
    let sizes = args.iter().map(|x| x.bits).collect::<Vec<_>>();
    if let Some(f) = defs.iter().find(|f| f.name == op) {
        if sizes == f.inputs {
            return Ok(f.body.substitute(&args));
        }
        return Err(format!("incorrect arguments for {op}"));
    }
    let n = *sizes.first().ok_or_else(|| format!("unknown value {op}"))?;
    if sizes == [n, n] && op == format!("join{}", 2 * n) {
        let mut it = args.into_iter();
        return join(it.next().unwrap(), it.next().unwrap());
    }
    let bits = match op {
        "wide" if sizes == [32] => 64,
        "low" if sizes == [64] => 32,
        _ if sizes == [n] && matches!(n, 8 | 16 | 32) && op == format!("sx{n}") => 2 * n,
        _ if sizes == [n] && matches!(n, 8 | 16) && op == format!("zx{n}") => 2 * n,
        _ if sizes == [n] && matches!(n, 16 | 32) && op == format!("low{}", n / 2) => n / 2,
        _ if sizes == [n] && op == format!("msb{n}") => 1,
        _ if word(n)
            && sizes == [n, n]
            && (op == format!("udiv{n}") || op == format!("urem{n}"))
            && crate::evaluate::run(&args[1], &[]).is_some_and(|k| k != 0) =>
        {
            n
        }
        "choose" if sizes.len() == 3 && n == 1 && sizes[1] == sizes[2] => sizes[1],
        _ if sizes == [n] && op == format!("nz{n}") => 1,
        _ if sizes == [n] && op == format!("inv{n}") => n,
        _ if sizes == [n, n]
            && (op == format!("and{n}") || op == format!("or{n}") || op == format!("xor{n}")) =>
        {
            n
        }
        _ if sizes == [n, n] && (op == format!("lt{n}") || op == format!("eq{n}")) => 1,
        _ if word(n)
            && sizes == [n, n]
            && ["add", "sub", "mul"]
                .iter()
                .any(|p| op == format!("{p}{n}")) =>
        {
            n
        }
        _ if sizes == [n]
            && (op.starts_with(&format!("shl{n}_")) || op.starts_with(&format!("shr{n}_"))) =>
        {
            let k = op
                .split_once('_')
                .ok_or("invalid shift")?
                .1
                .parse::<u64>()
                .map_err(|_| "invalid shift")?;
            if !word(n) || !k.is_power_of_two() || !shift_ok(n, k) {
                return Err("invalid shift".into());
            }
            n
        }
        _ => return Err(format!("unsupported AnTT application {op} on {sizes:?}")),
    };
    if !word(n) && !matches!(n, 1 | 8 | 16) {
        return Err(format!("unsupported width {n} for {op}"));
    }
    Ok(Expr::app(bits, op, args))
}

struct Parser<'a> {
    tokens: &'a [&'a str],
    params: &'a [&'a str],
    widths: &'a [u8],
    defs: &'a [Function],
}

impl<'a> Parser<'a> {
    fn peek(&self) -> &str {
        self.tokens.first().copied().unwrap_or("")
    }
    fn take(&mut self) -> Res<&'a str> {
        let (&name, tail) = self.tokens.split_first().ok_or("incomplete expression")?;
        self.tokens = tail;
        Ok(name)
    }
    fn atom(&mut self) -> Res<Expr> {
        let name = self.take()?;
        let mut x = if name == "(" {
            let mut x = self.term()?;
            if self.peek() == "," {
                self.take()?;
                x = join(x, self.term()?)?;
            }
            if self.take()? != ")" {
                return Err("expected closing parenthesis".into());
            }
            x
        } else if let Some(i) = self.params.iter().position(|x| *x == name) {
            Expr::arg(self.widths[i], i)
        } else if let Some(f) = self
            .defs
            .iter()
            .find(|f| f.name == name && f.inputs.is_empty())
        {
            f.body.clone()
        } else if let Some(x) = numeral(name) {
            x
        } else if name == "off" || name == "on" {
            Expr::lit(1, u64::from(name == "on"))
        } else if let Some(n) = name
            .strip_prefix("zero")
            .or_else(|| name.strip_prefix("ones"))
        {
            let bits = n.parse::<u8>().map_err(|_| "invalid constant")?;
            if !bits.is_power_of_two() || bits > 64 {
                return Err("invalid word width".into());
            }
            Expr::lit(
                bits,
                if name.starts_with("ones") {
                    mask(bits)
                } else {
                    0
                },
            )
        } else {
            return Err(format!("unknown value {name}"));
        };
        while self.peek() == "." {
            self.take()?;
            let bits = x.bits / 2;
            if bits == 0 {
                return Err("cannot project a bit".into());
            }
            let offset = match self.take()? {
                "0" => 0,
                "1" => bits,
                _ => return Err("expected .0 or .1".into()),
            };
            let term = match x.term {
                Term::Slice(i, y) => Term::Slice(i + offset, y),
                _ => Term::Slice(offset, Box::new(x)),
            };
            x = Expr { bits, term };
        }
        Ok(x)
    }
    fn term(&mut self) -> Res<Expr> {
        let name = self.peek();
        if matches!(name, "(" | "off" | "on")
            || self.params.contains(&name)
            || self
                .defs
                .iter()
                .any(|f| f.name == name && f.inputs.is_empty())
            || numeral(name).is_some()
            || name.starts_with("ones")
            || name.starts_with("zero")
        {
            return self.atom();
        }
        let op = self.take()?;
        let mut args = Vec::new();
        while !matches!(self.peek(), "" | ")" | ",") {
            args.push(self.atom()?);
        }
        apply(op, args, self.defs)
    }
}

pub fn declarations(text: &str) -> Res<Vec<Function>> {
    let mut lines: Vec<String> = Vec::new();
    for raw in text.lines() {
        let line = raw.split("--").next().unwrap_or("").trim_end();
        if line.is_empty() {
            continue;
        }
        if line.starts_with(char::is_whitespace) {
            lines
                .last_mut()
                .ok_or("unexpected indentation")?
                .push_str(line);
        } else {
            lines.push(line.to_string());
        }
    }
    let mut lines = lines
        .iter()
        .skip_while(|s| s.starts_with("from lox.Word use "));
    let mut defs: Vec<Function> = Vec::new();
    while let Some(signature) = lines.next() {
        let (f, sig) = signature
            .strip_prefix("abbrev pub ")
            .and_then(|s| s.split_once(':'))
            .ok_or_else(|| format!("unsupported declaration {signature}"))?;
        let name = f.trim();
        if !identifier(name) || defs.iter().any(|f| f.name == name) {
            return Err(format!("bad or duplicate name {name}"));
        }
        let mut inputs = sig
            .split('→')
            .map(|s| match s.trim() {
                "Bit" => Ok(1),
                "W8" => Ok(8),
                "W16" => Ok(16),
                "W32" => Ok(32),
                "W64" => Ok(64),
                _ => Err("expected Bit, W8, W16, W32 or W64"),
            })
            .collect::<Result<Vec<u8>, _>>()?;
        let output = inputs.pop().ok_or("missing output")?;
        let (lhs, rhs) = lines
            .next()
            .and_then(|s| s.split_once('='))
            .ok_or("missing equation")?;
        let mut args = lhs.split_whitespace();
        if args.next() != Some(name) {
            return Err(format!("expected equation for {name}"));
        }
        let params = args.collect::<Vec<_>>();
        if params.len() != inputs.len()
            || params
                .iter()
                .enumerate()
                .any(|(i, p)| !identifier(p) || params[..i].contains(p))
        {
            return Err(format!("invalid parameters for {name}"));
        }
        let spaced = rhs
            .replace('(', " ( ")
            .replace(')', " ) ")
            .replace(',', " , ")
            .replace('.', " . ");
        let tokens = spaced.split_whitespace().collect::<Vec<_>>();
        let mut parser = Parser {
            tokens: &tokens,
            params: &params,
            widths: &inputs,
            defs: &defs,
        };
        let body = parser.term()?;
        if !parser.tokens.is_empty() || body.bits != output {
            return Err(format!("unexpected tokens or wrong width in {name}"));
        }
        defs.push(Function {
            name: name.to_string(),
            inputs,
            body,
            location: String::new(),
        });
    }
    if defs.is_empty() {
        return Err("no executable AnTT definitions".into());
    }
    Ok(defs)
}

fn native(n: u8) -> &'static str {
    match n {
        1 => "bool",
        8 => "uint8_t",
        16 => "uint16_t",
        32 => "uint32_t",
        64 => "uint64_t",
        _ => unreachable!(),
    }
}

fn cpp(x: &Expr) -> String {
    let n = x.bits;
    match &x.term {
        Term::Arg(i) => format!("arg{i}"),
        Term::Const(v) if n == 1 => (*v != 0).to_string(),
        Term::Const(v) => format!("{v:#x}{}", if n == 64 { "ull" } else { "u" }),
        Term::Pair(a, b) => {
            let lo = cpp(a);
            if b.term == Term::Const(0) {
                return lo;
            }
            let wide = if n == 64 { "uint64_t" } else { "uint32_t" };
            format!("(({wide}({}) << {}) | {lo})", cpp(b), n / 2)
        }
        Term::Slice(start, y) => {
            let mut a = cpp(y);
            if *start > 0 {
                a = format!("({a} >> {start})");
            }
            if n + start < y.bits {
                a = format!("({a} & {:#x}u)", mask(n));
            }
            if n == 1 {
                format!("bool({a})")
            } else if n <= 32 && y.bits == 64 {
                format!("uint32_t({a})")
            } else {
                a
            }
        }
        Term::App(op, xs) => {
            let a = cpp(&xs[0]);
            let code = op.trim_end_matches(|c: char| c.is_ascii_digit());
            match code {
                "choose" => format!("({a} ? {} : {})", cpp(&xs[1]), cpp(&xs[2])),
                "wide" | "low" | "zx" | "nz" => format!("{}({a})", native(n)),
                "sx" => format!("{}(int{}_t({a}))", native(n), xs[0].bits),
                "msb" => format!("bool({a} >> {})", xs[0].bits - 1),
                "inv" => format!("({}{a})", if n == 1 { "!" } else { "~" }),
                _ if op.starts_with("sh") => format!(
                    "({a} {} {})",
                    if op.starts_with("shl") { "<<" } else { ">>" },
                    &op[6..]
                ),
                _ => {
                    let sign = match code {
                        "add" => "+",
                        "sub" => "-",
                        "mul" => "*",
                        "udiv" => "/",
                        "urem" => "%",
                        "and" if n == 1 => "&&",
                        "or" if n == 1 => "||",
                        "and" => "&",
                        "or" => "|",
                        "xor" => "^",
                        "lt" => "<",
                        "eq" => "==",
                        _ => unreachable!(),
                    };
                    format!("({a} {sign} {})", cpp(&xs[1]))
                }
            }
        }
    }
}

pub fn generate(text: &str, only: &[String]) -> Res<(String, String, Vec<String>)> {
    let defs = declarations(text)?;
    let names = if only.is_empty() {
        defs.iter().map(|f| f.name.clone()).collect()
    } else {
        only.to_vec()
    };
    let mut code = String::from("#include <stdint.h>\n");
    let mut header = String::from("#pragma once\n#include <stdint.h>\n\n");
    for name in &names {
        let f = defs
            .iter()
            .find(|f| &f.name == name)
            .ok_or_else(|| format!("unknown export {name}"))?;
        let args = f
            .inputs
            .iter()
            .enumerate()
            .map(|(i, n)| format!("{} arg{i}", native(*n)))
            .collect::<Vec<_>>()
            .join(", ");
        let sig = format!("{} {name}({args})", native(f.body.bits));
        header.push_str(&format!("{sig};\n"));
        code.push_str(&format!("\n{sig} {{\n  return {};\n}}\n", cpp(&f.body)));
    }
    Ok((code, header, names))
}
