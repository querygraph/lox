use super::proof;
use lux::{
    evaluate,
    ir::{Expr, Function, mask},
    ops, reverse, word,
};

#[test]
fn all_legal_shift_counts_round_trip_through_the_word_syntax() {
    for n in [32u8, 64] {
        let x = Expr::arg(n, 0);
        for op in ["<<", ">>"] {
            for count in 0..n {
                let body = ops::binary(op, n, x.clone(), Expr::lit(32, u64::from(count))).unwrap();
                let input = 0x89ab_cdef_0123_4567_u64 & mask(n);
                let expected = if op == "<<" {
                    (input << count) & mask(n)
                } else {
                    input >> count
                };
                assert_eq!(evaluate::run(&body, &[input]), Some(expected));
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
