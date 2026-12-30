use super::proof;
use lox::{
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
    let modules = "\"cache\": 6 modules checked; not checked: 0 files with statements alone, 0 second files with the same items; not read: 1 other file, the folder \"cache/records\"";
    let theorem = "\"lox.checked_f\" : \"lox.Goals.Goal_f\"\n-- it rests on 9 other items; items that took an answer from native code: 0; axioms: none";
    let log = format!(
        "{}  antt\n{}  core\n----- Lox replay -----\n\
         kernel: new\n{modules}\nkernel: proved\n{modules}\nchecked: 123 items\n\
         native extensions enabled: none; items that took an answer from native code: 0\n\n\
         {theorem}\npassed\n",
        "a".repeat(64),
        "b".repeat(64),
    );
    let claims = ["lox.checked_f".to_string()];
    proof::evidence(&log, &claims).unwrap();
    let large = log.replace("not checked:", "left for last: 1 large proof; not checked:");
    proof::evidence(&large, &claims).unwrap();
    assert!(proof::evidence(&large.replacen("0 files", "1 file", 1), &claims).is_err());
    let extra = theorem.replace("_f", "_g");
    let both = log.replace("passed", &format!("{extra}\npassed"));
    let requested = ["lox.checked_g".into(), "lox.checked_f".into()];
    proof::evidence(&both, &requested).unwrap();
    assert!(proof::evidence(&both, &claims).is_err());
    assert!(proof::evidence(&both, &[claims[0].clone(), claims[0].clone()]).is_err());
    assert!(proof::evidence(&log.replace(theorem, ""), &[]).is_err());
    // Total counts alone miss a duplicate summary on one side, or a
    // second theorem with an invalid trust report.
    for bad in [
        log.replace(&format!("kernel: proved\n{modules}"), &format!("{modules}\nkernel: proved")),
        log.replacen("6 modules", "5 modules", 1),
        log.replace("passed", &format!("{theorem}\npassed")),
        both.replace(&extra, &extra.replace("axioms: none", "axioms: X")),
        log.replace("passed", "native extensions enabled: Bad\npassed"),
        log.replace("passed", "kernel: proved\npassed"),
        log.replace("passed", "----- Lox replay -----\npassed"),
        log.replace("passed", "-- it rests on 1 other item; items that took an answer from native code: 0; axioms: none\npassed"),
    ] {
        assert!(proof::evidence(&bad, &claims).is_err(), "{bad}");
    }
    for (before, after) in [
        ("kernel: proved", ""),
        ("kernel: new", "kernel: proved"),
        ("not checked: 0", "not checked: 1"),
        ("axioms: none", "axioms: bad"),
        ("Goal_f", "Goal_g"),
        ("passed", "failed"),
        ("extensions enabled: none", "extensions enabled: nat"),
    ] {
        assert!(proof::evidence(&log.replace(before, after), &claims).is_err());
    }
}

#[test]
#[ignore = "requires both AnTT kernels"]
fn closed_integer_evaluations() {
    use lox::{integer, ir::Function};
    let mut code = vec![];
    let mut spec = vec![];
    let mut claims = vec![];
    let inputs = [
        ("/", 32, 37, 5, false, 7),
        ("%", 32, 37, 5, false, 2),
        ("/", 32, (-37i64) as u64, 5, true, (-7i64) as u64),
        ("%", 32, (-37i64) as u64, 5, true, (-2i64) as u64),
        ("/", 64, u64::MAX, 0x8000_0000_0000_0000, false, 1),
        (
            "%",
            64,
            u64::MAX,
            0x8000_0000_0000_0000,
            false,
            0x7fff_ffff_ffff_ffff,
        ),
    ];
    let applied = inputs.map(|(op, n, x, y, sign, expected)| {
        let term = integer::apply(op, n, Expr::lit(n, x), Expr::lit(n, y), sign);
        (term.unwrap().value, expected)
    });
    let counted = [
        (integer::zeros(Expr::lit(32, 40), false).value, 3),
        (integer::zeros(Expr::lit(64, 40), true).value, 58),
        (integer::ones(&Expr::lit(64, u64::MAX - 8)), 63),
        (
            integer::swap(&Expr::lit(32, 0x0102_0304)).unwrap(),
            0x0403_0201,
        ),
    ];
    for (i, (body, expected)) in applied.into_iter().chain(counted).enumerate() {
        let n = body.bits;
        let mut f = Function {
            name: format!("case{i}"),
            inputs: vec![1],
            body,
            location: "test".into(),
        };
        claims.push(format!("lox.checked_{}", f.name));
        code.push(f.clone());
        f.body = Expr::lit(n, expected);
        spec.push(f);
    }
    let dir = tempfile::tempdir().unwrap();
    proof::project(dir.path(), &code, Some(&word::model(&spec)), None).unwrap();
    if let Err(e) = proof::replay(dir.path(), &claims, 120) {
        let log = std::fs::read_to_string(dir.path().join("kernels.log")).unwrap_or_default();
        panic!("{e:#}\n{log}");
    }
}

#[test]
#[ignore = "requires both AnTT kernels"]
fn closed_witness_and_universal_claim_reject_tampering() {
    use std::fs;
    let x = Expr::arg(1, 0);
    for failure in [false, true] {
        let dir = tempfile::tempdir().unwrap();
        let f = Function {
            name: "subject".into(),
            inputs: vec![1],
            body: if failure {
                x.clone()
            } else {
                Expr::app(1, "or1", vec![x.clone(), x.clone().not_bit()])
            },
            location: "test".into(),
        };
        let mut goal = f.clone();
        goal.body = Expr::lit(1, 1);
        let rule = super::rules::Rule {
            spec: word::model(std::slice::from_ref(&goal)),
            guard: None,
            safety: vec![],
            kind: super::rules::Kind::Equality,
            actual: f.body.clone(),
            expected: goal.body.clone(),
            definitions: vec![goal],
            outputs: vec![],
        };
        proof::project(dir.path(), std::slice::from_ref(&f), Some(&rule.spec), None).unwrap();
        let reduction =
            super::decision::reduce(dir.path(), &f, &rule, Expr::lit(1, 1), None, None).unwrap();
        let (suffix, before, after) = if failure {
            assert_eq!(reduction.counterexample, Some(vec![0]));
            (
                "failure_subject",
                "decision_subject off)",
                "decision_subject on)",
            )
        } else {
            assert!(reduction.counterexample.is_none());
            ("subject", "arg0) Word.on", "arg0) Word.off")
        };
        let claims = [format!("lox.checked_{suffix}")];
        proof::replay(dir.path(), &claims, 90).unwrap();
        let goals = dir.path().join("src/Goals.antt");
        let original = fs::read_to_string(&goals).unwrap();
        assert_eq!(original.matches(before).count(), 1);
        fs::write(goals, original.replace(before, after)).unwrap();
        let err = proof::replay(dir.path(), &claims, 90).unwrap_err();
        assert!(err.is::<proof::Refused>(), "{err:#}");
        let log = fs::read_to_string(dir.path().join("kernels.log")).unwrap();
        assert!(log.contains("Lox: AnTT refused"), "{log}");
    }
}

#[test]
fn many_live_checks_keep_every_obligation_and_fit_on_the_stack() {
    use super::frontend::Obligation;
    assert_eq!(Obligation::conjunction(&[]), Expr::lit(1, 1));
    let count = 16_385;
    let checks = (0..count)
        .map(|i| Obligation {
            description: String::new(),
            condition: Expr::arg(1, i),
        })
        .collect::<Vec<_>>();
    let all = Obligation::conjunction(&checks);
    let mut args = vec![1; count];
    assert_eq!(evaluate::run(&all, &args), Some(1));
    for i in [0, 1, count / 2, count - 2, count - 1] {
        args[i] = 0;
        assert_eq!(evaluate::run(&all, &args), Some(0));
        args[i] = 1;
    }
}
