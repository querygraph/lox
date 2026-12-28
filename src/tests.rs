use super::proof;
use lux::{
    flow,
    ir::{Expr, Function, mask},
    layout, ops, reverse, word,
};

#[test]
fn shifted_blocks_match_native_bits() {
    for width in [32u8, 64] {
        for count in 0..width {
            for left in [false, true] {
                // Shifting a word of ones marks every non-padding bit.
                let ones = mask(width);
                let live = if left { ones << count } else { ones >> count };
                for start in 0..width {
                    for size in 1..=width - start {
                        let span = layout::shift_block(width, count, left, start, size);
                        let bits = (live >> start) & mask(size);
                        assert_eq!(span.zero, bits == 0);
                        assert_eq!(span.full, bits == mask(size));
                        if span.full {
                            assert!(span.first + size <= width);
                            assert_eq!(
                                span.first,
                                if left { start - count } else { start + count }
                            );
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn only_reachable_transfers_leave_a_block() {
    use flow::{BREAK, CONTINUE, PASS, RET, STOP, choice, loop_exit, sequence, switch_exit};
    assert_eq!(sequence(RET, PASS), RET);
    assert_eq!(sequence(STOP, RET), STOP);
    let paths = choice(BREAK, CONTINUE);
    assert_eq!(switch_exit(paths), choice(PASS, CONTINUE));
    assert_eq!(loop_exit(paths, false, false), PASS);
    assert_eq!(loop_exit(CONTINUE, false, false), STOP);
    assert_eq!(loop_exit(CONTINUE, false, true), PASS);
    assert_eq!(loop_exit(RET, true, false), choice(PASS, RET));
}

#[test]
fn every_shift_on_every_one_hot_word() {
    for n in [32u8, 64] {
        assert!(!layout::shift_ok(n, u64::from(n)));
        for count in 0..n {
            for left in [false, true] {
                for bit in 0..n {
                    let x = 1u64 << bit;
                    let expected = if left {
                        (x << count) & mask(n)
                    } else {
                        x >> count
                    };
                    let mut actual = 0;
                    for i in 0..n {
                        let source = layout::source_bit(n, count, i, left);
                        assert!(source <= n);
                        if source == bit {
                            actual |= 1u64 << i;
                        }
                    }
                    assert_eq!(actual, expected);
                }
            }
        }
    }
}

#[test]
fn all_legal_shift_counts_round_trip_through_the_word_syntax() {
    for n in [32u8, 64] {
        let x = Expr::arg(n, 0);
        for op in ["<<", ">>"] {
            for count in 0..n {
                let body = ops::binary(op, n, x.clone(), Expr::lit(32, u64::from(count))).unwrap();
                let f = Function {
                    name: "shift".to_string(),
                    inputs: vec![n],
                    body,
                    location: String::new(),
                };
                let model = word::model(&[f]);
                let (_, _, exports) = reverse::generate(&model, &[]).unwrap();
                assert_eq!(exports, ["shift"]);
            }
            assert!(ops::binary(op, n, x.clone(), Expr::lit(32, u64::from(n))).is_err());
            assert!(ops::binary(op, n, x.clone(), x.clone()).is_err());
        }
    }
}

#[test]
fn no_unchecked_equations() {
    for bad in [
        "",
        "axiom f : W32",
        "abbrev pub f : W32 → W32\nf x = unknown x",
        "abbrev pub f : W32 → W32\nf x = x )",
        "abbrev pub f : W32 → W32\nf x = shr32_32 x",
        "abbrev pub f : W32 → W32\nf x = wide x",
        "abbrev pub f : W32 → W32\nf x = x\nf y = y",
    ] {
        assert!(reverse::generate(bad, &[]).is_err(), "{bad}");
    }
}

#[test]
fn reject_incomplete_evidence() {
    let log = format!(
        "{}  antt\n{}  core\n----- Lux replay -----\n{}",
        "a".repeat(64),
        "b".repeat(64),
        concat!(
            "kernel: new\nnot checked: 0 files with statements alone, 0 second files\n",
            "kernel: proved\nnot checked: 0 files with statements alone, 0 second files\n",
            "native extensions enabled: none; items that took an answer from native code: 0\n",
            "\"lux.checked_f\" : \"lux.Goals.Goal_f\"\n",
            "-- it rests on 9 other items; items that took an answer from native code: 0; axioms: none\npassed\n"
        )
    );
    let claims = ["lux.checked_f".to_string()];
    proof::evidence(&log, &claims).unwrap();
    for (before, after) in [
        ("kernel: proved", ""),
        ("axioms: none", "axioms: bad"),
        ("Goal_f", "Goal_g"),
        ("passed", "failed"),
        ("extensions enabled: none", "extensions enabled: nat"),
    ] {
        assert!(proof::evidence(&log.replace(before, after), &claims).is_err());
    }
}
