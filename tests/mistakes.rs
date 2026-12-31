//! Break one check at a time in a copy of Lox and see which test notices.
//!
//! `LOX_MISTAKES=all` runs the whole list, which takes hours, and
//! `LOX_MISTAKES="name;name"` a part of it.
use std::{
    fs,
    path::Path,
    process::{Command, Stdio},
};

const DATA: &str = "src/frontend/lower/data.rs";
const ADMIT: &str = "src/frontend/lower/admit.rs";
const LOWER: &str = "src/frontend/lower.rs";
const RULES: &str = "src/rules.rs";
const ASSESS: &str = "src/assess.rs";

/// Another check refuses the same programs, so no test can notice these.
const COVERED: &[&str] = &["accept unions", "accept volatile objects"];

/// The name of a mistake, its file, the right text and the wrong one.
#[rustfmt::skip]
const MISTAKES: &[(&str, &str, &str, &str)] = &[
    // Conditions in the reports.
    ("no name for an unnamed parameter", LOWER, "name.unwrap_or_else(|| place.clone())", "name.unwrap_or_default()"),
    ("no name for an unnamed input", LOWER, "            x.path.clone_from(&place);\n", "            let _ = x;\n"),
    ("count parameters from 0", LOWER, "format!(\"parameter {}\", i + 1)", "format!(\"parameter {}\", i)"),
    ("no condition for this", LOWER, "} else if state::is_instance(f) {", "} else if false {"),
    ("no condition for views", LOWER, "            if seq.view() {\n                domain.push", "            if false {\n                domain.push"),
    ("assess drops the conditions", ASSESS, "                .chain(&target.domain)\n", ""),
    // Records and references.
    ("read a mutable member", ADMIT, " && !f.is_mutable(),", ","),
    ("read a bit-field", ADMIT, " && !f.is_bit_field()", ""),
    ("accept library records", ADMIT, "        owner.is_in_main_file()\n            && matches!(", "        matches!("),
    ("accept unions", ADMIT, "K::ClassDecl | K::StructDecl | K::ClassTemplate\n            ),\n        \"expected a field of", "K::ClassDecl | K::StructDecl | K::ClassTemplate | K::UnionDecl\n            ),\n        \"expected a field of"),
    ("accept volatile parameters", DATA, "    ensure!(!t.is_volatile_qualified(), \"volatile access\");\n    Ok(t)", "    Ok(t)"),
    ("accept volatile objects", DATA, "            !t.is_volatile_qualified()\n                && t.get_kind()", "            t.get_kind()"),
    ("accept volatile locals", DATA, "        ensure!(!t.is_volatile_qualified(), \"volatile local\");\n", ""),
    ("accept a reference that can write", DATA, "            t.is_const_qualified()\n                ||", "            true ||"),
    ("accept another record type", DATA, "record(peel(e)?)? == record(formal)?,", "record(peel(e)?).is_ok() && record(formal).is_ok(),"),
    ("accept a member of another record", DATA, "t.get_declaration().map(|d| d.get_canonical_entity())\n                    == member", "t.get_declaration().map(|d| d.get_canonical_entity())\n                    != None || None == member"),
    ("accept a base class in a local record", DATA, "K::Destructor | K::BaseSpecifier)", "K::Destructor)"),
    ("accept a destructor in a local record", DATA, "K::Destructor | K::BaseSpecifier)", "K::BaseSpecifier)"),
    ("mix up two references", DATA, "format!(\"{path}.\")", "\"p.\".to_string()"),
    // Names in contracts.
    ("drop this-> before the parameters", RULES, "\"lox_field_$1\"", "\"$1\""),
    ("allow a hidden field", RULES, "!target.formals.iter().any(|param| param == member)", "true"),
    ("allow macros", RULES, "used.iter().find(|w| macros.contains(**w))", "used.iter().find(|_| false)"),
    ("only macros at the end of the unit", RULES, "files.iter().map(String::as_str).chain([listed])", "files.iter().take(0).map(String::as_str).chain([listed])"),
    ("only macros in the files", RULES, ".chain([listed])", ".chain([&listed[..0]])"),
    ("allow split macro lines", RULES, "text.replace(\"\\\\\\r\\n\", \"\").replace(\"\\\\\\n\", \"\")", "text.to_owned()"),
    ("allow types of another size", RULES, "t.get_sizeof().is_ok_and(|n| n == *size)", "t.get_sizeof().is_ok_and(|n| n == *size || n > 0)"),
    ("allow types of another sign", RULES, "t.is_signed_integer() == *signed", "(t.is_signed_integer() == *signed || true)"),
    ("allow a bool type", RULES, "t.get_kind() != TypeKind::Bool", "true"),
    ("allow names that are no types", RULES, "!(alias\n            && expected", "!(!alias || expected"),
    ("allow own words", RULES, "let own = |name: &str| name == \"result\" || name == \"old\";", "let own = |_: &str| false;"),
    ("refuse words of the library", RULES, "own(&name) && d.is_in_system_header() && d.get_semantic_parent() != Some(root)", "false"),
    ("allow own words as fields", RULES, "return owner == class;", "return owner == class && false;"),
    ("allow template parameters", RULES, "other = parameters.into_iter().find(|p| differs(*p));", "other = parameters.into_iter().find(|p| differs(*p) && false);"),
    ("allow own words as parameters", RULES, ".find(|p| differs(*p));\n    root", ".find(|p| differs(*p) && false);\n    root"),
    // Pointers to const and members that change on their own.
    ("accept mutable members", DATA, "ensure!(!f.is_mutable(), \"an object with the mutable member {name}\");", ""),
    ("accept bit-fields", DATA, "        ensure!(!f.is_bit_field(), \"a pointer to a record with a bit-field\");\n", ""),
    ("accept base classes", DATA, "        bases(d).is_empty(),\n", "        true,\n"),
    ("do not look into base classes", DATA, "        stable(b.get_type().context(\"base type\")?)?;\n", "        let _ = b;\n"),
    ("do not look into members", DATA, "        stable(f.get_type().context(\"field type\")?)\n            .with_context(|| format!(\"an object with the member {name}\"))?;\n", ""),
    ("no check for references", DATA, "                stable(t)?;\n", ""),
    ("no check for pointers", DATA, "    stable(t)?;\n    simple(d)?;", "    simple(d)?;"),
    ("accept a pointer that can write", DATA, "    ensure!(t.is_const_qualified(), \"only pointers to const parameters\");\n", ""),
    ("accept library members", DATA, "d.is_in_main_file() && matches!(d.get_kind(), K::ClassDecl | K::StructDecl)", "matches!(d.get_kind(), K::ClassDecl | K::StructDecl)"),
    ("accept a pointer to a union", DATA, "d.is_in_main_file() && matches!(d.get_kind(), K::ClassDecl | K::StructDecl)", "d.is_in_main_file()"),
    ("accept incomplete records", DATA, "        d.get_definition().is_some(),\n", "        true,\n"),
    ("mix up two records", DATA, "Record::Entry(format!(\"{path}->\")", "Record::Entry(\"p->\".to_string()"),
    ("mix up two integers", DATA, "path: format!(\"*{path}\"),", "path: \"*p\".to_string(),"),
    ("accept another pointer type", DATA, "                target(source)? == target(formal)?,", "                target(source).is_ok() && target(formal).is_ok(),"),
    ("leave out the condition", LOWER, "TypeKind::LValueReference | TypeKind::Pointer", "TypeKind::LValueReference"),
    ("accept a changed parameter", RULES, ".find(|w| target.changed.iter().any(|x| x == w))", ".find(|_| false)"),
    ("accept volatile members", DATA, "        ensure!(!t.is_volatile_qualified(), \"volatile access\");\n        let Some(e)", "        let Some(e)"),
    ("accept volatile arrays", DATA, "        ensure!(!t.is_volatile_qualified(), \"volatile access\");\n        let Some(e) = t.get_element_type() else { break };", "        let Some(e) = t.get_element_type() else {\n            ensure!(!t.is_volatile_qualified(), \"volatile access\");\n            break;\n        };"),
    ("no condition for references", LOWER, "TypeKind::LValueReference | TypeKind::Pointer", "TypeKind::Pointer"),
];

/// Groups of tests, the ones that notice most mistakes first.
#[rustfmt::skip]
const TESTS: &[(&str, &[&str])] = &[
    (
        "records and pointers",
        &[
            "--test", "admission", "--", "--include-ignored", "--test-threads=2",
            "pointers", "conditions_", "volatile_", "members_that", "records",
            "parameters_and_locals",
        ],
    ),
    (
        "contracts",
        &[
            "--test", "admission", "--", "--include-ignored", "--test-threads=2",
            "contracts_", "postconditions",
        ],
    ),
    (
        "other admission",
        &[
            "--test", "admission", "--", "--include-ignored", "--test-threads=2",
            "--skip", "pointers", "--skip", "conditions_", "--skip", "volatile_",
            "--skip", "members_that", "--skip", "records", "--skip",
            "parameters_and_locals", "--skip", "contracts_", "--skip", "postconditions",
        ],
    ),
    // A method reads its own members without a parameter.
    (
        "members of this",
        &[
            "--test", "features", "--", "--include-ignored", "--test-threads=2",
            "unsupported_member_access",
        ],
    ),
    ("random", &["--bin", "lox", "random_", "--", "--ignored"]),
    (
        "examples",
        &["--test", "differential", "--", "--include-ignored", "examples"],
    ),
];

fn good(file: &str) -> String {
    fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join(file)).unwrap()
}

/// A changed source must not silently shorten the list.
#[test]
fn every_mistake_has_one_place() {
    let mut names = MISTAKES.iter().map(|m| m.0).collect::<Vec<_>>();
    names.sort();
    names.dedup();
    assert_eq!(names.len(), MISTAKES.len(), "two mistakes share a name");
    assert!(COVERED.iter().all(|c| names.contains(c)));
    let lost = MISTAKES.iter().filter_map(|(name, file, from, to)| {
        let n = good(file).matches(from).count();
        (n != 1 || from == to).then(|| format!("{name}: {n} places in {file}"))
    });
    let lost = lost.collect::<Vec<_>>();
    assert!(lost.is_empty(), "{}", lost.join("\n"));
}

/// Run one group in the copy and return its output if it fails.
fn failure(copy: &Path, target: &Path, tests: &[&str]) -> Option<String> {
    let run = Command::new(env!("CARGO"))
        .args(["test", "--locked", "--offline"])
        .args(tests)
        .current_dir(copy)
        .env("CARGO_TARGET_DIR", target)
        .env("LOX_BATCHES", "2")
        .env_remove("LOX_MISTAKES")
        .stdin(Stdio::null())
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&run.stdout) + String::from_utf8_lossy(&run.stderr);
    (!run.status.success()).then(|| text.into_owned())
}

#[test]
#[ignore = "requires FTLC, runs for hours and needs LOX_MISTAKES"]
fn every_mistake_is_noticed() {
    let Ok(wanted) = std::env::var("LOX_MISTAKES") else {
        return println!("LOX_MISTAKES is not set");
    };
    let wanted = wanted.split(';').map(str::trim).collect::<Vec<_>>();
    let known = |w: &&str| *w == "all" || MISTAKES.iter().any(|m| m.0 == *w);
    assert!(wanted.iter().all(known), "an unknown mistake");
    let dir = tempfile::tempdir().unwrap();
    let copy = dir.path().join("lox");
    fs::create_dir(&copy).unwrap();
    for part in fs::read_dir(env!("CARGO_MANIFEST_DIR")).unwrap() {
        let part = part.unwrap();
        let name = part.file_name();
        if ["target", "build", "editors", ".git", ".tools"].contains(&name.to_str().unwrap()) {
            continue;
        }
        let status = Command::new("cp")
            .arg("-R")
            .arg(part.path())
            .arg(&copy)
            .status();
        assert!(status.unwrap().success());
    }
    let target = Path::new(env!("CARGO_TARGET_TMPDIR")).join("mistakes");
    for (group, tests) in TESTS {
        if let Some(text) = failure(&copy, &target, tests) {
            panic!("{group} fails without a mistake\n{text}");
        }
    }
    let mut missed = Vec::new();
    for (name, file, from, to) in MISTAKES {
        if !wanted.iter().any(|w| w == name || *w == "all") {
            continue;
        }
        let text = good(file);
        assert_eq!(text.matches(from).count(), 1, "{name}");
        fs::write(copy.join(file), text.replace(from, to)).unwrap();
        let found = TESTS.iter().find_map(|(group, tests)| {
            let text = failure(&copy, &target, tests)?;
            // A mistake that does not compile says nothing about the tests.
            assert!(!text.contains("could not compile"), "{name}\n{text}");
            let failed = text
                .lines()
                .filter(|l| l.starts_with("test ") && l.ends_with("FAILED"));
            let failed = failed.collect::<Vec<_>>().join("; ");
            // Neither does a run that stops before its tests.
            assert!(!failed.is_empty(), "{name}\n{text}");
            Some(format!("{group}: {failed}"))
        });
        println!("{name}: {}", found.as_deref().unwrap_or("NOT NOTICED"));
        if found.is_none() && !COVERED.contains(name) {
            missed.push(*name);
        }
        fs::write(copy.join(file), text).unwrap();
    }
    assert!(missed.is_empty(), "not noticed: {}", missed.join("; "));
}
