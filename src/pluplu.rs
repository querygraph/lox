//! Independent names for public claims, including two translation-unit
//! local pairs whose source spelling is deliberately the same.
pub const SPEC: &str = include_str!("../pluplu/Spec.antt");
pub const PROOF: &str = include_str!("../pluplu/Proof.antt");

pub fn export(file: &str, id: &str) -> Option<&'static str> {
    TARGETS.iter().find_map(|&(unit, cpp, public)| {
        let expected = match public {
            "under" | "two" | "tier_used" | "step_budget" => "fast.h",
            "vec_size" | "vec_empty" => "base.h",
            "list_op" => "prelude.h",
            "node_tag" | "node_lbr" | "node_sup" | "if_flag" | "row_at" => "store.h",
            _ => unit,
        };
        (file == expected && cpp == id).then_some(public)
    })
}

pub fn selected_proof(name: &str) -> Option<String> {
    let mut blocks = PROOF.split("\npub proof_");
    let prefix = blocks.next()?;
    let key = if name == "ref_pair_key" {
        "pair_key"
    } else {
        name
    };
    let block = blocks.find(|b| b.starts_with(&format!("{key} :")))?;
    Some(format!(
        "{prefix}\npub proof_{}\n",
        block.replace(key, name)
    ))
}

/// (translation unit used for extraction, C++ name, AnTT export).
pub const TARGETS: &[(&str, &str, &str)] = &[
    ("fast_tc.cpp", "node_tag", "node_tag"),
    ("fast_tc.cpp", "node_lbr", "node_lbr"),
    ("fast_tc.cpp", "node_sup", "node_sup"),
    ("fast_tc.cpp", "if_flag", "if_flag"),
    ("fast_tc.cpp", "FK::under", "under"),
    ("fast_tc.cpp", "FK::two", "two"),
    ("fast_tc.cpp", "pair_key", "pair_key"),
    ("ref_tc.cpp", "pair_key", "ref_pair_key"),
    ("fast_tc.cpp", "row_at", "row_at"),
    ("reader.cpp", "name_mark", "name_mark"),
    ("fast_tc.cpp", "is_lit_tag", "fast_literal"),
    ("ref_tc.cpp", "is_lit_tag", "ref_literal"),
    ("ref_term.cpp", "is_binder_tag", "is_binder_tag"),
    ("ref_term.cpp", "app_hash", "app_hash"),
    ("bignum.cpp", "kara_scratch", "kara_scratch"),
    ("fast_eval.cpp", "lines_between", "lines_between"),
    ("fast_tc.cpp", "Tier::used", "tier_used"),
    ("fast_tc.cpp", "FK::steps_in_all", "step_budget"),
    ("fast_tc.cpp", "Vec::size", "vec_size"),
    ("fast_tc.cpp", "Vec::empty", "vec_empty"),
    ("fast_tc.cpp", "Prelude::list_op", "list_op"),
    ("check.cpp", "run_of", "run_of"),
];
