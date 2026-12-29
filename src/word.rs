use crate::ir::{Expr, Function, Term, mask, ty};
use crate::layout::shift_block;
use std::collections::BTreeSet;

fn fill(n: u8, ones: bool) -> String {
    match (n, ones) {
        (1, false) => "off".into(),
        (1, true) => "on".into(),
        (_, false) => format!("zero{n}"),
        (_, true) => format!("ones{n}"),
    }
}

// Collapse a whole aligned span into a projection. For logical shifts
// padding is confined to one end, so two padded endpoints imply all zero.
fn block(width: u8, count: u8, left: bool, start: u8, size: u8) -> String {
    let span = shift_block(width, count, left, start, size);
    if span.zero {
        return fill(size, false);
    }
    if span.full && span.first & (size - 1) == 0 {
        let mut path = String::from("x");
        let mut k = width;
        while k > size {
            k /= 2;
            path.push_str(if span.first & k == 0 { ".0" } else { ".1" });
        }
        return path;
    }
    let h = size / 2;
    format!(
        "({}, {})",
        block(width, count, left, start, h),
        block(width, count, left, start + h, h)
    )
}

pub fn library() -> String {
    let mut out = include_str!("Word.antt").to_string();
    let mut def = |name: &str, sig: &str, args: &str, body: &str| {
        out.push_str(&format!(
            "\nabbrev pub {name} : {sig}\n{name}{args} = {body}\n"
        ));
    };
    for n in [2, 4, 8, 16, 32, 64] {
        let h = n / 2;
        let half = ty(h);
        let t = ty(n);
        def(&t, "Type 0", "", &format!("{half} × {half}"));
        def(
            &format!("msb{n}"),
            &format!("{t} → Bit"),
            " x",
            &format!("msb{h} x.1"),
        );
        def(
            &format!("bit{n}"),
            &format!("Bit → {t}"),
            " x",
            &format!("(bit{h} x, {})", fill(h, false)),
        );
        def(
            &format!("copies{n}"),
            &format!("Bit → {t}"),
            " x",
            &format!("(copies{h} x, copies{h} x)"),
        );
        if h >= 8 {
            def(
                &format!("sx{h}"),
                &format!("{half} → {t}"),
                " x",
                &format!("(x, copies{h} (msb{h} x))"),
            );
            if h < 32 {
                def(
                    &format!("zx{h}"),
                    &format!("{half} → {t}"),
                    " x",
                    &format!("(x, zero{h})"),
                );
                def(&format!("low{h}"), &format!("{t} → {half}"), " x", "x.0");
            }
        }
        def(
            &format!("mux{n}"),
            &format!("Bit → {t} → {t} → {t}"),
            " c x y",
            &format!("(mux{h} c x.0 y.0, mux{h} c x.1 y.1)"),
        );
        def(
            &format!("join{n}"),
            &format!("{half} → {half} → {t}"),
            " x y",
            "(x, y)",
        );
        for ones in [false, true] {
            let v = fill(h, ones);
            def(&fill(n, ones), &t, "", &format!("({v}, {v})"));
        }
        for op in ["and", "or", "xor"] {
            def(
                &format!("{op}{n}"),
                &format!("{t} → {t} → {t}"),
                " x y",
                &format!("({op}{h} x.0 y.0, {op}{h} x.1 y.1)"),
            );
        }
        def(
            &format!("inv{n}"),
            &format!("{t} → {t}"),
            " x",
            &format!("(inv{h} x.0, inv{h} x.1)"),
        );
        def(
            &format!("nz{n}"),
            &format!("{t} → Bit"),
            " x",
            &format!("or1 (nz{h} x.0) (nz{h} x.1)"),
        );
        def(
            &format!("cmp{n}"),
            &format!("{t} → {t} → Bit → Bit"),
            " x y rest",
            &format!("cmp{h} x.1 y.1 (cmp{h} x.0 y.0 rest)"),
        );
        def(
            &format!("carry{n}"),
            &format!("{half} → {half} → ({half} × Bit) → {t} × Bit"),
            " x y lo",
            &format!("((lo.0, (adc{h} x y lo.1).0), (adc{h} x y lo.1).1)"),
        );
        def(
            &format!("adc{n}"),
            &format!("{t} → {t} → Bit → {t} × Bit"),
            " x y c",
            &format!("carry{n} x.1 y.1 (adc{h} x.0 y.0 c)"),
        );
        if n >= 8 {
            def(
                &format!("eq{n}"),
                &format!("{t} → {t} → Bit"),
                " x y",
                &format!("inv1 (nz{n} (xor{n} x y))"),
            );
        }
        if n < 32 {
            continue;
        }
        def(
            &format!("lt{n}"),
            &format!("{t} → {t} → Bit"),
            " x y",
            &format!("cmp{n} x y off"),
        );
        for (dir, left) in [("shr", false), ("shl", true)] {
            let mut step = 1;
            let mut barrel = String::from("x");
            while step < n {
                def(
                    &format!("{dir}{n}_{step}"),
                    &format!("{t} → {t}"),
                    " x",
                    &block(n, step, left, 0, n),
                );
                let name = format!("take_{dir}{n}_{step}");
                def(
                    &name,
                    &format!("{t} → Bit → {t}"),
                    " x c",
                    &format!("mux{n} c ({dir}{n}_{step} x) x"),
                );
                let mut bit = String::from("k");
                let mut index = n / 2;
                while index > 0 {
                    bit.push_str(if step.trailing_zeros() & u32::from(index) == 0 {
                        ".0"
                    } else {
                        ".1"
                    });
                    index /= 2;
                }
                barrel = format!("({name} {barrel} {bit})");
                step *= 2;
            }
            def(
                &format!("v{dir}{n}"),
                &format!("{t} → {t} → {t}"),
                " x k",
                &barrel,
            );
        }
        def(
            &format!("add{n}"),
            &format!("{t} → {t} → {t}"),
            " x y",
            &format!("(adc{n} x y off).0"),
        );
        def(
            &format!("sub{n}"),
            &format!("{t} → {t} → {t}"),
            " x y",
            &format!("(adc{n} x (inv{n} y) on).0"),
        );
        // Restoring division, streaming the high bit first. After consuming
        // k bits the partial remainder fits in k bits. No carry is lost on
        // the next shift. A zero divisor is excluded by the C++ safety VC.
        let pair = format!("{t} × {t}");
        def(
            &format!("reduce{n}"),
            &format!("{t} → {t} → {t} → {pair}"),
            " y q r",
            &format!("(or{n} q (bit{n} (inv1 (lt{n} r y))), mux{n} (lt{n} r y) r (sub{n} r y))"),
        );
        def(
            &format!("consume{n}_1"),
            &format!("{t} → ({pair}) → Bit → {pair}"),
            " y s x",
            &format!("reduce{n} y (shl{n}_1 s.0) (or{n} (shl{n}_1 s.1) (bit{n} x))"),
        );
        let mut size = 2;
        while size <= n {
            let prev = size / 2;
            def(
                &format!("consume{n}_{size}"),
                &format!("{t} → ({pair}) → W{size} → {pair}"),
                " y s x",
                &format!("consume{n}_{prev} y (consume{n}_{prev} y s x.1) x.0"),
            );
            size *= 2;
        }
        for (kind, i) in [("udiv", 0), ("urem", 1)] {
            def(
                &format!("{kind}{n}"),
                &format!("{t} → {t} → {t}"),
                " x y",
                &format!("(consume{n}_{n} y (zero{n}, zero{n}) x).{i}"),
            );
        }
        def(
            &format!("product{n}_1"),
            &format!("{t} → Bit → {t}"),
            " x y",
            &format!("mux{n} y x zero{n}"),
        );
        let mut m = 2;
        while m <= n {
            let b = m / 2;
            def(
                &format!("product{n}_{m}"),
                &format!("{t} → W{m} → {t}"),
                " x y",
                &format!("add{n} (product{n}_{b} x y.0) (shl{n}_{b} (product{n}_{b} x y.1))"),
            );
            m *= 2;
        }
        def(
            &format!("mul{n}"),
            &format!("{t} → {t} → {t}"),
            " x y",
            &format!("product{n}_{n} x y"),
        );
    }
    def("wide", "W32 → W64", " x", "(x, zero32)");
    def("low", "W64 → W32", " x", "x.0");
    out
}

pub fn render(x: &Expr, names: &mut BTreeSet<String>) -> String {
    match &x.term {
        Term::Arg(i) => format!("arg{i}"),
        Term::Const(v) if *v == 0 || *v == mask(x.bits) => {
            let name = fill(x.bits, *v != 0);
            names.insert(name.clone());
            name
        }
        Term::Const(v) => {
            let h = x.bits / 2;
            render(
                &Expr::app(
                    x.bits,
                    &format!("join{}", x.bits),
                    vec![Expr::lit(h, *v), Expr::lit(h, *v >> h)],
                ),
                names,
            )
        }
        Term::App(f, args) => {
            names.insert(f.clone());
            let args = args
                .iter()
                .map(|x| render(x, names))
                .collect::<Vec<_>>()
                .join(" ");
            format!("({f} {args})")
        }
        Term::Slice(..) | Term::Pair(..) => unreachable!("only FTLC expressions enter the model"),
    }
}

pub fn params(f: &Function, typed: bool) -> String {
    f.inputs
        .iter()
        .enumerate()
        .map(|(i, n)| {
            if typed {
                format!("(arg{i} : {})", ty(*n))
            } else {
                format!("arg{i}")
            }
        })
        .collect::<Vec<_>>()
        .join(" ")
}

/// The telescope of a theorem. A nullary function gives a closed claim.
pub fn quantifiers(f: &Function) -> String {
    if f.inputs.is_empty() {
        String::new()
    } else {
        format!("{} → ", params(f, true))
    }
}

// For a proof by bit reduction, each selection has to reduce under
// projections even when the discriminator is still a variable.
fn pointwise(x: &mut Expr) {
    if let Term::App(f, args) = &mut x.term {
        if f == "choose" && x.bits > 1 {
            *f = format!("mux{}", x.bits);
        }
        for arg in args {
            pointwise(arg);
        }
    }
}

pub fn circuit_model(fs: &[Function]) -> String {
    let mut fs = fs.to_vec();
    for f in &mut fs {
        pointwise(&mut f.body);
    }
    model(&fs)
}

pub fn model(fs: &[Function]) -> String {
    let mut names = BTreeSet::new();
    let mut text = String::new();
    for f in fs {
        let types = f
            .inputs
            .iter()
            .chain([&f.body.bits])
            .map(|n| ty(*n))
            .collect::<Vec<_>>();
        names.extend(types.iter().cloned());
        let sig = types.join(" → ");
        let body = render(&f.body, &mut names);
        let name = &f.name;
        text.push_str(&format!(
            "\nabbrev pub {name} : {sig}\n{name} {} = {body}\n",
            params(f, false)
        ));
    }
    format!(
        "from lox.Word use {}\n{text}",
        names.into_iter().collect::<Vec<_>>().join(", ")
    )
}
