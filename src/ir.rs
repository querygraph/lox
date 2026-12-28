//! Word expressions shared by the two front ends. Argument slots are
//! positional so rebinding a source parameter cannot capture a helper.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    Arg(usize),
    Const(u64),
    App(String, Vec<Expr>),
    Slice(u8, Box<Expr>),
    Pair(Box<Expr>, Box<Expr>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expr {
    pub bits: u8,
    pub term: Term,
}

#[derive(Clone)]
pub struct Function {
    pub name: String,
    pub inputs: Vec<u8>,
    pub body: Expr,
    pub location: String,
}

pub fn mask(bits: u8) -> u64 {
    u64::MAX >> (64 - bits)
}

pub fn ty(n: u8) -> String {
    if n == 1 {
        "Bit".to_string()
    } else {
        format!("W{n}")
    }
}

impl Expr {
    pub fn arg(bits: u8, i: usize) -> Self {
        Self {
            bits,
            term: Term::Arg(i),
        }
    }

    pub fn lit(bits: u8, x: u64) -> Self {
        Self {
            bits,
            term: Term::Const(x & mask(bits)),
        }
    }

    pub fn app(bits: u8, name: &str, args: Vec<Expr>) -> Self {
        Self {
            bits,
            term: Term::App(name.to_string(), args),
        }
    }

    pub fn substitute(&self, args: &[Expr]) -> Self {
        let term = match &self.term {
            Term::Arg(i) => return args[*i].clone(),
            Term::Const(_) => return self.clone(),
            Term::App(f, xs) => {
                Term::App(f.clone(), xs.iter().map(|x| x.substitute(args)).collect())
            }
            Term::Slice(i, x) => Term::Slice(*i, Box::new(x.substitute(args))),
            Term::Pair(x, y) => {
                Term::Pair(Box::new(x.substitute(args)), Box::new(y.substitute(args)))
            }
        };
        Self {
            bits: self.bits,
            term,
        }
    }
}
