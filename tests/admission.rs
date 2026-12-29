//! Lox lowers only declarations and forms it knows. One case for each kind
//! of unknown one, since a property it overlooks makes a proof false.
use serde_json::Value;
use std::{fs, process::Command};

/// The reason why `f` has no model, or None if it has one.
fn refusal(source: &str) -> Option<String> {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("case.cpp"), source).unwrap();
    let run = Command::new(env!("CARGO_BIN_EXE_lox"))
        .current_dir(dir.path())
        .args(["coverage", "case.cpp", "--only", "f", "--json"])
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&run.stdout);
    let report: Value = serde_json::from_str(&text).unwrap_or_default();
    if let Some(e) = report["error"].as_str() {
        return Some(e.to_owned());
    }
    let Some(row) = report["rows"].get(0) else {
        panic!("{source}\n{text}\n{}", String::from_utf8_lossy(&run.stderr));
    };
    if row["model"] == "word" {
        return None;
    }
    assert_eq!(row["model"], "unsupported", "{source}\n{row}");
    Some(row["word_error"].as_str().unwrap().to_owned())
}

fn refused(cases: &[(&str, &str)]) {
    let wrong = cases
        .iter()
        .filter_map(|(reason, source)| match refusal(source) {
            Some(found) if found.contains(reason) => None,
            found => Some(format!("{source}\n  {found:?}, not {reason:?}\n")),
        })
        .collect::<String>();
    assert!(wrong.is_empty(), "{wrong}");
}

#[test]
#[ignore = "requires FTLC"]
fn functions() {
    refused(&[
        (
            "attribute AsmLabelAttr",
            "unsigned f(unsigned x) asm(\"_other\");\nunsigned f(unsigned x) { return x; }",
        ),
        (
            "attribute VisibilityAttr",
            "__attribute__((visibility(\"hidden\"))) unsigned f(unsigned x) { return x; }",
        ),
        (
            "attribute weak",
            "__attribute__((weak)) unsigned f(unsigned x) { return x; }",
        ),
        (
            "attribute noreturn",
            "[[noreturn]] unsigned f(unsigned x) { return x; }",
        ),
        (
            "function type",
            "__attribute__((noreturn)) unsigned f(unsigned x) { return x; }",
        ),
        (
            "function type",
            "unsigned g(unsigned x) { return x; }\n__attribute__((noreturn)) unsigned g(unsigned x);\nunsigned f(unsigned x) { return g(x); }",
        ),
        (
            "attribute noreturn",
            "[[noreturn]] unsigned g(unsigned x) { return x; }\nunsigned f(unsigned x) { return g(x); }",
        ),
        (
            "attribute PureAttr",
            "__attribute__((pure)) unsigned f(unsigned x) { return x; }",
        ),
        (
            "attribute ConstAttr",
            "__attribute__((const)) unsigned f(unsigned x) { return x; }",
        ),
        (
            "implicit attribute",
            "unsigned f(unsigned x) { return x; }\n__attribute__((constructor)) unsigned f(unsigned);",
        ),
        (
            "function type",
            "__attribute__((preserve_most)) unsigned f(unsigned x) { return x; }",
        ),
        ("function type", "unsigned f(unsigned x, ...) { return x; }"),
        (
            "implicit attribute",
            "extern \"C\" int abs(int x) { return 5; }\nint f(int x) { return abs(x); }",
        ),
        (
            "statement ThrowExpr",
            "unsigned f(unsigned x) noexcept { if (x == 1u) throw 3; return x; }",
        ),
        (
            "body",
            "unsigned f(unsigned x) try { return x; } catch (...) { return 0u; }",
        ),
    ]);
}

#[test]
#[ignore = "requires FTLC"]
fn parameters_and_locals() {
    refused(&[
        ("volatile", "unsigned f(volatile unsigned x) { return x; }"),
        (
            "attribute AnnotateAttr",
            "unsigned f(__attribute__((annotate(\"x\"))) unsigned x) { return x; }",
        ),
        (
            "automatic local",
            "unsigned f(unsigned x) { thread_local unsigned y = x; return y; }",
        ),
        (
            "automatic local",
            "unsigned f(unsigned x) { static unsigned y = x; return y; }",
        ),
        (
            "automatic local",
            "unsigned y;\nunsigned f(unsigned x) { extern unsigned y; return x; }",
        ),
        (
            "volatile",
            "unsigned f(unsigned x) { volatile unsigned y = x; return y; }",
        ),
        (
            "attribute cleanup",
            "void g(unsigned*);\nunsigned f(unsigned x) { __attribute__((cleanup(g))) unsigned y = x; return y; }",
        ),
        (
            "attribute aligned",
            "unsigned f(unsigned x) { alignas(16) unsigned y = x; return y; }",
        ),
    ]);
}

#[test]
#[ignore = "requires FTLC"]
fn records() {
    refused(&[
        (
            "attribute PackedAttr on a record",
            "struct [[gnu::packed]] S { unsigned char t; unsigned x; };\nunsigned f(const S& s) { return s.x; }",
        ),
        (
            "attribute PackedAttr on a field",
            "struct S { unsigned char t; __attribute__((packed)) unsigned x; };\nunsigned f(const S& s) { return s.x; }",
        ),
        (
            "attribute AnnotateAttr on a record",
            "struct __attribute__((annotate(\"x\"))) S { unsigned x; };\nunsigned f(const S& s) { return s.x; }",
        ),
        (
            "attribute no_unique_address",
            "struct S { [[no_unique_address]] unsigned x; };\nunsigned f(const S& s) { return s.x; }",
        ),
        (
            "bit-field",
            "struct S { unsigned x : 7; };\nunsigned f(const S& s) { return s.x; }",
        ),
        (
            "mutable",
            "struct S { mutable unsigned x; };\nunsigned f(const S& s) { return s.x; }",
        ),
        (
            "volatile",
            "struct S { volatile unsigned x; };\nunsigned f(const S& s) { return s.x; }",
        ),
        (
            "class or struct",
            "union S { unsigned x; bool y; };\nunsigned f(const S& s) { return s.x; }",
        ),
        (
            "direct record member",
            "struct B { unsigned x; };\nstruct S : B {};\nunsigned f(const S& s) { return s.x; }",
        ),
        (
            "different record",
            "struct B { unsigned x; };\nstruct S : B { unsigned x; };\nunsigned g(const B& b) { return b.x; }\nunsigned f(const S& s) { return g(s); }",
        ),
    ]);
}

#[test]
#[ignore = "requires FTLC"]
fn calls_and_statements() {
    refused(&[
        (
            "unsupported type",
            "unsigned f(unsigned x, unsigned (*g)(unsigned)) { return g(x); }",
        ),
        (
            "without a definition",
            "unsigned g(unsigned x);\nunsigned f(unsigned x) { return g(x); }",
        ),
        (
            "recursive",
            "unsigned f(unsigned x) { return x ? f(x - 1u) : 0u; }",
        ),
        (
            "definition",
            "unsigned f(unsigned x) { return __builtin_popcount(x); }",
        ),
        (
            "unsupported",
            "unsigned f(unsigned x) { __builtin_assume(x != 0u); return x; }",
        ),
        (
            "unsupported",
            "unsigned f(unsigned x) { [[assume(x != 0u)]]; return x; }",
        ),
        (
            "unsupported",
            "unsigned f(unsigned x) { if (x) __builtin_unreachable(); return x; }",
        ),
        (
            "unsupported",
            "unsigned f(unsigned x) { asm volatile(\"nop\"); return x; }",
        ),
        (
            "unsupported",
            "unsigned f(unsigned x) { goto done; done: return x; }",
        ),
        (
            "unsupported",
            "unsigned f(unsigned x) { switch (x) { default: return x; } }",
        ),
        (
            "unsupported",
            "unsigned f(unsigned x) { try { return x; } catch (...) { return 0u; } }",
        ),
        (
            "control statement",
            "unsigned f(unsigned x) { unsigned s = x; if (s = 5u; x) return s; return s; }",
        ),
        (
            "control statement",
            "unsigned f(unsigned x) { if (unsigned y = x) return y; return x; }",
        ),
        (
            "control statement",
            "unsigned f(unsigned x) { unsigned a[2] = {x, 1u}, s = x; for (s = 0u; unsigned v : a) s += v; return s; }",
        ),
    ]);
}

#[test]
#[ignore = "requires FTLC"]
fn constants_literals_and_casts() {
    refused(&[
        (
            "constant arithmetic",
            "constexpr unsigned g(unsigned x) { return x; }\nconstexpr unsigned K = g(3u);\nunsigned f(unsigned x) { return x + K; }",
        ),
        (
            "constant arithmetic",
            "const unsigned K = 3.9;\nunsigned f(unsigned x) { return x + K; }",
        ),
        (
            "attribute weak",
            "__attribute__((weak)) extern const unsigned K = 3u;\nunsigned f(unsigned x) { return x + K; }",
        ),
        (
            "storage of this program",
            "thread_local const unsigned K = 3u;\nunsigned f(unsigned x) { return x + K; }",
        ),
        (
            "volatile",
            "volatile const unsigned K = 3u;\nunsigned f(unsigned x) { return x + K; }",
        ),
        (
            "plain character",
            "unsigned f(unsigned x) { return x + 'ab'; }",
        ),
        (
            "plain character",
            "unsigned f(unsigned x) { return x + L'a'; }",
        ),
        ("static_cast", "bool f(unsigned x) { return (bool&)x; }"),
        (
            "static_cast",
            "using R = unsigned char&;\nunsigned f(unsigned x) { return R(x); }",
        ),
        (
            "unsupported",
            "unsigned f(unsigned x) { return reinterpret_cast<const unsigned char&>(x); }",
        ),
        (
            "unsupported",
            "unsigned f(unsigned x) { return const_cast<unsigned&>(x); }",
        ),
        (
            "without type",
            "unsigned f(int x) { return __builtin_bit_cast(unsigned, x); }",
        ),
        ("unsupported", "unsigned f(unsigned x) { return x * 1.5; }"),
    ]);
}

#[test]
#[ignore = "requires FTLC"]
fn names_from_system_headers() {
    refused(&[
        (
            "macro EAGAIN",
            "#include <cerrno>\nint f(int x) { return x ^ EAGAIN; }",
        ),
        (
            "macro PATH_MAX",
            "#include <climits>\n#include <array>\nunsigned long f(const std::array<unsigned, PATH_MAX / 1024>& a) { return a.size(); }",
        ),
        (
            "macro EAGAIN",
            "#include <cerrno>\nenum E : int { AGAIN = EAGAIN };\nint f(int x) { return x ^ AGAIN; }",
        ),
        (
            "macro EAGAIN",
            "#include <cerrno>\nconst int K = EAGAIN;\nint f(int x) { return x ^ K; }",
        ),
        (
            "macro EAGAIN",
            "#include <cerrno>\nconst int K = EAGAIN;\nconst int L = K + 1;\nint f(int x) { return x ^ L; }",
        ),
        (
            "type uint_fast16_t",
            "#include <cstdint>\nunsigned long f(unsigned long x) { return static_cast<uint_fast16_t>(x); }",
        ),
        (
            "type uint_fast16_t",
            "#include <cstdint>\nusing W = uint_fast16_t;\nunsigned long f(unsigned long x) { W y = static_cast<W>(x); return y; }",
        ),
        (
            "type mode_t",
            "#include <sys/types.h>\nunsigned f(mode_t x) { return x; }",
        ),
        (
            "storage of this program",
            "#include <new>\nunsigned long f(unsigned long x) { return x + std::hardware_destructive_interference_size; }",
        ),
    ]);
}

#[test]
#[ignore = "requires FTLC"]
fn directives() {
    refused(&[
        (
            "#pragma weak f",
            "#pragma weak f\nunsigned f(unsigned x) { return x; }",
        ),
        (
            "#pragma redefine_extname",
            "#pragma redefine_extname f g\nunsigned f(unsigned x) { return x; }",
        ),
        (
            "implicit attribute on a record",
            "#pragma pack(1)\nstruct S { unsigned char t; unsigned x; };\nunsigned f(const S& s) { return s.x; }",
        ),
        (
            "#pragma weak f",
            "_Pragma(\"weak f\")\nunsigned f(unsigned x) { return x; }",
        ),
        (
            "directive or label in an assembly statement",
            "void other() { asm volatile(\"nop # .set f, g\"); }\nunsigned f(unsigned x) { return x; }",
        ),
        (
            "#pragma GCC optimize",
            "#pragma GCC optimize (\"fast-math\")\nunsigned f(unsigned x) { return x; }",
        ),
        (
            "unsupported statement",
            "unsigned f(unsigned x) {\n#pragma clang loop unroll(full)\n    for (unsigned i = 0u; i < 3u; ++i) ++x;\n    return x;\n}",
        ),
    ]);
}

/// Such a source must not exhaust the stack of Lox or, where a flag prevents
/// it, of the parser.
#[test]
#[ignore = "requires FTLC"]
fn deep_nesting() {
    let source = |left: &str, right: &str| {
        let (left, right) = (left.repeat(1000), right.repeat(1000));
        format!("unsigned f(unsigned x) {{ return {left}x{right}; }}")
    };
    let sources = [
        ("nested too deeply", source("", " + x")),
        ("nested too deeply", source("~", "")),
        ("nested too deeply", source("x ? 1u : ", "")),
        ("nesting level exceeded", source("(", ")")),
        ("nesting level exceeded", source("unsigned(", ")")),
    ];
    refused(&sources.each_ref().map(|(reason, s)| (*reason, s.as_str())));
}

#[test]
#[ignore = "requires FTLC"]
fn known_declarations_pass() {
    for source in [
        "[[nodiscard, gnu::always_inline]] inline unsigned f([[maybe_unused]] unsigned x) { return x; }",
        "[[deprecated]] static unsigned g(unsigned x) noexcept { return x; }\nunsigned f(unsigned x) { return g(x); }",
        "__attribute__((noinline, hot)) unsigned f(unsigned x) { [[maybe_unused]] unsigned y = x; return x; }",
        "#include <cstdint>\nstd::uint32_t f(uint32_t x) { return x ^ UINT32_MAX; }",
        "#include <cstddef>\nstd::size_t f(size_t x) { return x; }",
        "struct [[nodiscard]] S final { alignas(16) unsigned x; };\nunsigned f(const S& s) { return s.x; }",
        "inline constexpr unsigned K = 3u;\nstatic const unsigned L = K << 1;\nunsigned f(unsigned x) { return x + L; }",
        "enum class E : unsigned { A = 3u };\nunsigned f(unsigned x) { return x + static_cast<unsigned>(E::A); }",
        "#pragma once\n#pragma GCC diagnostic ignored \"-Wunused\"\nunsigned f(unsigned x) { return x; }",
        "void other() { asm volatile(\"nop\" : : : \"memory\"); }\nunsigned f(unsigned x) { return x; }",
        "unsigned f(unsigned x) { return x + 'a'; }",
        "unsigned operator\"\"_k(unsigned long long x) { return 5u; }\nunsigned f(unsigned x) { return x + 3_k; }",
    ] {
        assert_eq!(refusal(source), None, "{source}");
    }
}
