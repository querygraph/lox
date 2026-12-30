//! Compare the bit-vector interpreter with independent, wider arithmetic.
//! The kernel tests for the generated AnTT live in src/tests.rs.
use lox::{
    evaluate::run,
    integer::{apply, cast, ones, swap, zeros},
    ir::{Expr, mask},
};

fn sign(n: u8, x: u64) -> i128 {
    let shift = 128 - n;
    ((i128::from(x)) << shift) >> shift
}

#[test]
fn conversion_preserves_the_promoted_value_or_its_low_bits() {
    for n in [8, 16, 32, 64] {
        for target in [1, 8, 16, 32, 64] {
            for signed in [false, true] {
                let expr = cast(target, signed, Expr::arg(n, 0));
                for k in 0..=u16::MAX {
                    let x = if n <= 16 {
                        u64::from(k) & mask(n)
                    } else {
                        u64::from(k).wrapping_mul(0x84da_7c52_aa17_b6ef) & mask(n)
                    };
                    let val = if target == 1 {
                        u64::from(x != 0)
                    } else if signed {
                        sign(n, x) as u64
                    } else {
                        x
                    };
                    let want = val & mask(target);
                    assert_eq!(run(&expr, &[x]), Some(want));
                    assert_eq!(run(&cast(target, signed, Expr::lit(n, x)), &[]), Some(want));
                }
            }
        }
    }
}

#[test]
fn signed_and_unsigned_endpoints_and_shift_counts() {
    for n in [32, 64] {
        let top = 1u64 << (n - 1);
        let mut samples = vec![
            0,
            1,
            2,
            3,
            5,
            7,
            31,
            32,
            63,
            64,
            top / 2 - 1,
            top / 2,
            top - 1,
            top,
            top + 1,
            mask(n) - 2,
            mask(n) - 1,
            mask(n),
        ];
        let mut rand = 17u64;
        for _ in 0..32 {
            rand = rand.wrapping_mul(6364136223846793005).wrapping_add(1);
            samples.push(rand & mask(n));
        }
        for signed in [false, true] {
            for op in ["+", "-", "*", "/", "%", "<", ">=", "<<", ">>"] {
                let width = if matches!(op, "<" | ">=") { 1 } else { n };
                let expr = apply(op, width, Expr::arg(n, 0), Expr::arg(n, 1), signed).unwrap();
                for &a in &samples {
                    for b in samples.iter().copied().chain(0..=u64::from(n)) {
                        let x = if signed { sign(n, a) } else { i128::from(a) };
                        let y = if signed { sign(n, b) } else { i128::from(b) };
                        let in_range =
                            |z: i128| !signed || (-i128::from(top)..i128::from(top)).contains(&z);
                        let (ok, r) = match op {
                            "+" => (in_range(x + y), (x + y) as u64),
                            "-" => (in_range(x - y), (x - y) as u64),
                            "*" if signed => (in_range(x * y), (x * y) as u64),
                            "*" => (true, a.wrapping_mul(b)),
                            "/" | "%" if y == 0 => (false, 0),
                            "/" => (in_range(x / y), (x / y) as u64),
                            "%" => (in_range(x / y), (x % y) as u64),
                            "<" => (true, u64::from(x < y)),
                            ">=" => (true, u64::from(x >= y)),
                            _ if y < 0 || y >= i128::from(n) => (false, 0),
                            "<<" => (true, a << b),
                            ">>" => (true, (x >> b) as u64),
                            _ => unreachable!(),
                        };
                        let safe = expr
                            .condition
                            .as_ref()
                            .is_none_or(|bit| run(bit, &[a, b]) == Some(1));
                        assert_eq!(ok, safe, "definedness for {x} {op} {y} at {n} bits");
                        if ok {
                            assert_eq!(
                                run(&expr.value, &[a, b]),
                                Some(r & mask(n)),
                                "{x} {op} {y} at {n} bits"
                            );
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn counts_and_byte_order_match_the_machine() {
    for n in [32u8, 64] {
        let x = Expr::arg(n, 0);
        let [low, high] = [false, true].map(|leading| zeros(x.clone(), leading));
        let (ones, swap) = (ones(&x), swap(&x).unwrap());
        // Every run of ones, its complement, and other words.
        let runs = (0..n).flat_map(|i| (1..=n - i).map(move |k| mask(k) << i));
        let mut rand = 17u64;
        let words = (0..2000).map(|_| {
            rand = rand.wrapping_mul(6364136223846793005).wrapping_add(1);
            rand >> (rand % 64)
        });
        for v in runs.flat_map(|r| [r, !r]).chain(words).chain([0]) {
            let v = v & mask(n);
            let [some, other] = [&low, &high].map(|c| run(c.condition.as_ref().unwrap(), &[v]));
            assert_eq!((some, other), (Some(u64::from(v != 0)), some));
            let shift = 64 - u32::from(n);
            if v != 0 {
                assert_eq!(run(&low.value, &[v]), Some(v.trailing_zeros().into()));
                assert_eq!(
                    run(&high.value, &[v]),
                    Some((v << shift).leading_zeros().into())
                );
            }
            assert_eq!(run(&ones, &[v]), Some(v.count_ones().into()));
            assert_eq!(run(&swap, &[v]), Some(v.swap_bytes() >> shift));
        }
    }
}

#[test]
fn signed_predicates_match_all_signed_byte_pairs() {
    use lox::definedness::{fits_difference, fits_sum, valid_quotient};
    // Check the sign tests independently of the expression constructors.
    // C++ promotes smaller operands before arithmetic. The two's complement
    // sign criterion itself works at any word width.
    for a in i8::MIN..=i8::MAX {
        for b in i8::MIN..=i8::MAX {
            let different = (a < 0) != (b < 0);
            let changed = |z: i8| (z < 0) != (a < 0);
            assert_eq!(
                fits_sum(different, changed(a.wrapping_add(b))),
                a.checked_add(b).is_some()
            );
            assert_eq!(
                fits_difference(different, changed(a.wrapping_sub(b))),
                a.checked_sub(b).is_some()
            );
            let ok = valid_quotient(b != 0, a == i8::MIN, b == -1);
            assert_eq!(ok, a.checked_div(b).is_some());
            assert_eq!(ok, a.checked_rem(b).is_some());
        }
    }
}
