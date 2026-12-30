//! Lox lowers only declarations and forms it knows. One case for each kind
//! of unknown one, since a property it overlooks makes a proof false.
use serde_json::{Value, json};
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

/// FTLC asks its own library, and it can give another answer than the one
/// that Clang has read.
#[test]
#[ignore = "requires FTLC"]
fn choices_that_depend_on_the_library() {
    refused(&[
        (
            "which abs",
            "#include <cstdint>\nstatic unsigned long abs(unsigned long x) { return x + 1u; }\nunsigned long f() { return abs(7); }",
        ),
        (
            "which g",
            "#include <mutex>\ntemplate <class T> requires (sizeof(std::mutex) == 4) unsigned g(T x) { return 1u; }\ntemplate <class T> unsigned g(T x) { return 2u; }\nunsigned f(unsigned x) { return g(x); }",
        ),
        (
            "g may differ",
            "#include <mutex>\ntemplate <class T, bool B = (sizeof(std::mutex) == 4)> unsigned g(T x) { return B ? 1u : 2u; }\nunsigned f(unsigned x) { return g(x); }",
        ),
        (
            "R may differ",
            "#include <mutex>\ntemplate <class T, class = void> struct R { static constexpr unsigned v = 2; };\ntemplate <class T> struct R<T, std::enable_if_t<sizeof(std::mutex) == 4 && sizeof(T) == 4>> { static constexpr unsigned v = 1; };\nunsigned f(unsigned x) { return R<unsigned>::v; }",
        ),
        (
            "may differ",
            "#include <mutex>\ntemplate <class T, unsigned N> struct G { T x; G(T a) : x(a) {} unsigned size() const { return N; } };\ntemplate <class T> G(T) -> G<T, sizeof(std::mutex)>;\nunsigned f(unsigned x) { G g(x); return g.size(); }",
        ),
        (
            "which abs",
            "#include <cstdint>\nstatic unsigned long abs(unsigned long x) { return x + 1u; }\nstruct S { unsigned long m() const { return abs(7); } };\nunsigned long f(const S& s) { return s.m(); }",
        ),
        (
            "library function",
            "extern \"C\" unsigned long labs(unsigned long x) { return x + 1u; }\nunsigned long f(unsigned long x) { return labs(x); }",
        ),
    ]);
}

#[test]
#[ignore = "requires FTLC"]
fn choices_that_ftlc_confirms() {
    for source in [
        "unsigned g(unsigned long) { return 1u; }\nunsigned g(int) { return 2u; }\nnamespace n { class S { unsigned v; unsigned k(int x) const { return g(x) + v; } static unsigned s(int x) { return g(x); }\nunsigned k(long x) const { return g(2ul) + v; }\npublic: struct In { unsigned i(int x) const { return S::s(x) + g(x); } };\nunsigned m(int x) const { return k(x) + this->k(1l) + s(x); } }; }\nunsigned f(const n::S& s, const n::S::In& i) { return s.m(1) + i.i(2); }",
        "struct S { unsigned first = 0, n = 0; };\nunsigned first(unsigned x) { return x; }\nunsigned f(const S& s) { return s.n - s.first; }",
        "extern \"C\" unsigned own(unsigned x) { return x + 1u; }\nunsigned f(unsigned x) { return own(x); }",
        "#define TWICE(x) g(x) + g(x)\nunsigned g(unsigned long) { return 1u; }\nunsigned g(int);\nunsigned g(int) { return 2u; }\nunsigned f(int x) { return TWICE(x) + g(1ul); }",
        "template <class T, unsigned N> struct G { T x; unsigned size() const { return N; } };\nunsigned f(const G<unsigned, 3> &g) { return g.size() + g.x; }",
    ] {
        assert_eq!(refusal(source), None, "{source}");
    }
}

/// A contract that is not C++, or means something else in this program, must
/// not be read as one about a parameter.
#[test]
#[ignore = "requires FTLC and AnTT"]
fn contracts_name_what_they_say() {
    let record = "struct R { unsigned a, b; };\n";
    let method = |field: &str, claim: &str, param: &str, read: &str| {
        format!(
            "{record}struct T {{\n    unsigned {field};\n    //@ returns {claim}\n    unsigned f({param}) const {{ return this->{field} * 0u + {read}; }}\n}};\n"
        )
    };
    let function = |claim: &str, params: &str, body: &str| {
        format!("{record}//@ returns {claim}\nunsigned f({params}) {{ return {body}; }}\n")
    };
    let state = |claim: &str| {
        format!(
            "{record}struct T {{\n    unsigned a;\n    //@ ensures {claim}\n    void f(unsigned x) {{ this->a = x; }}\n}};\n"
        )
    };
    let named = |before: &str| {
        format!("{before}//@ returns (u32)x\nunsigned f(unsigned x) {{ return x; }}\n")
    };
    let wrong = [
        // A field and a parameter.
        ("field shadows a parameter: s", method("s", "this->s.a", "const R &s", "s.a")),
        ("field shadows a parameter: s", method("s", "this -> s . a", "const R &s", "s.a")),
        ("field shadows a parameter: s", method("s", "(*this).s.a", "const R &s", "s.a")),
        ("field shadows a parameter: s", method("s", "this->s.a", "R s", "s.a")),
        ("use of undeclared identifier 's'", method("a", "s.this->a", "const R &s", "this->a * 0u + s.a")),
        ("field shadows a parameter: a", method("a", "this->a[0]", "const unsigned (&a)[1]", "a[0]")),
        ("field shadows a parameter: s", method("s", "s", "const R &s", "0u * this->s")),
        ("field shadows a parameter: x", method("x", "(*this).x", "unsigned x", "x")),
        ("field shadows a parameter: x", method("x", "x", "unsigned x", "x")),
        ("field shadows a parameter: x", method("x", "this->x", "unsigned x", "this->x")),
        // A field of the same name in another record.
        ("use of undeclared identifier 's'", function("s.s.a", "const R &s", "s.a")),
        ("use of undeclared identifier 'r'", function("r.s.a", "const R &r, const R &s", "s.a + r.a * 0u")),
        ("use of undeclared identifier 's'", function("s->a", "const R &s", "s.a")),
        ("contract reads an unavailable field", function("this->a", "const R &s", "s.a")),
        // Neither a local variable nor a global one is a parameter.
        ("use of undeclared identifier 'y'", "//@ returns y\nunsigned f(unsigned x) { unsigned y = x; return y; }\n".into()),
        ("use of undeclared identifier 'K'", "const unsigned K = 3u;\n//@ returns K\nunsigned f(unsigned x) { return K; }\n".into()),
        ("contract reads an unavailable field", "const unsigned K = 3u;\nstruct T {\n    unsigned K;\n    //@ returns this->K\n    unsigned f() const { return ::K; }\n};\n".into()),
        // The receiver of a method that writes to it.
        ("invalid use of 'this'", state("(*this).a == x")),
        ("is not a structure or union", state("x.this->a == x")),
        ("use of undeclared identifier 'a'", state("a == x")),
        // The program's own type.
        ("gives u32 in a contract another meaning", named("using u32 = unsigned short;\n")),
        ("gives u32 in a contract another meaning", named("typedef int u32;\n")),
        ("gives u32 in a contract another meaning", "namespace n {\nusing u32 = unsigned short;\n//@ returns (u32)x\nunsigned f(unsigned x) { return x; }\n}\n".into()),
        ("gives u32 in a contract another meaning", "struct B { using u32 = unsigned short; };\nstruct T : B {\n    //@ returns (u32)x\n    static unsigned f(unsigned x) { return x; }\n};\n".into()),
        ("expected a function or method", "template<class u32>\n//@ returns (u32)x\nunsigned f(unsigned x) { return x; }\nunsigned g(unsigned x) { return f<unsigned short>(x); }\n".into()),
        ("gives u32 in a contract another meaning", "template<class u32> struct T {\n    //@ returns (u32)x\n    static unsigned f(unsigned x) { return x; }\n};\nunsigned g(unsigned x) { return T<unsigned short>::f(x); }\n".into()),
        ("gives u32 in a contract another meaning", "namespace n { using u32 = unsigned char; }\nusing n::u32;\n//@ returns (u32)x\nunsigned f(unsigned x) { return x; }\n".into()),
        ("gives u32 in a contract another meaning", "enum E { u32 };\n//@ returns (u32)x\nunsigned f(unsigned x) { return x; }\n".into()),
        // Words of the contract language.
        ("gives result in a contract another meaning", "const unsigned result = 1u;\n//@ ensures result == x\nunsigned f(unsigned x) { return x; }\n".into()),
        ("gives result in a contract another meaning", "struct T {\n    unsigned result;\n    //@ ensures result == x\n    unsigned f(unsigned x) const { return x; }\n};\n".into()),
        ("gives old in a contract another meaning", "unsigned old(unsigned x);\nstruct T {\n    unsigned a;\n    //@ ensures this->a == old(this->a) + 1u\n    void f() { this->a = this->a + 1u; }\n};\n".into()),
        // Macros, also those that are gone at the end.
        ("cannot use the macro u32", named("#define u32 unsigned short\n")),
        ("cannot use the macro u32", named("#define u32 unsigned short\n#undef u32\n")),
        ("cannot use the macro u32", named("# /* a */ define /* b\n*/ u32 unsigned short\n#undef u32\n")),
        ("cannot use the macro u32", named("#def\\\nine u\\\n32 unsigned short\n#undef u32\n")),
        ("cannot use the macro u32", named("%:define u32 unsigned short\n%:undef u32\n")),
        ("cannot use the macro u32", named("#include \"own.h\"\n")),
        ("cannot use the macro x", "#define x y\n//@ returns x\nunsigned f(unsigned x) { return x; }\n".into()),
        ("cannot use the macro a", "struct T {\n    unsigned a, b;\n#define a b\n    //@ returns this->a\n    unsigned f() const { return this->a; }\n#undef a\n};\n".into()),
        ("cannot use the macro unsigned", "#define unsigned int\n//@ returns (unsigned)x\nint f(int x) { return x; }\n".into()),
        ("gives u32 in a contract another meaning", named("struct u32 { unsigned x; operator unsigned() const; };\n")),
        ("gives u32 in a contract another meaning", named("namespace n { using u32 = unsigned char; }\nusing namespace n;\n")),
        ("cannot use the macro __INT_MAX__", "//@ returns x + __INT_MAX__\nunsigned f(unsigned x) { return x + __INT_MAX__; }\n".into()),
        ("gives uint8_t in a contract another meaning", "using uint8_t = bool;\n//@ returns (uint8_t)x\nunsigned f(unsigned x) { return x & 255u; }\n".into()),
        ("gives old in a contract another meaning", "//@ returns old\nunsigned f(unsigned old) { return old; }\n".into()),
        ("gives result in a contract another meaning", "//@ returns result\nunsigned f(unsigned result) { return result; }\n".into()),
        ("gives u32 in a contract another meaning", "template<class u32> unsigned g(unsigned x) { return x; }\n//@ returns (u32)x\nunsigned f(unsigned x) { return x; }\n".into()),
        ("gives u32 in a contract another meaning", "struct T {\n    using u32 = unsigned short;\n    unsigned a;\n    //@ returns (u32)a\n    unsigned f() const { return a; }\n};\n".into()),
    ];
    let assess = |source: &str| {
        let dir = tempfile::tempdir().unwrap();
        let own = "#define u32 unsigned short\n#undef u32\n";
        fs::write(dir.path().join("own.h"), own).unwrap();
        fs::write(dir.path().join("case.cpp"), source).unwrap();
        let run = Command::new(env!("CARGO_BIN_EXE_lox"))
            .current_dir(dir.path())
            .args(["assess", "case.cpp", "--out", "out"])
            .output()
            .unwrap();
        String::from_utf8(run.stdout).unwrap()
    };
    let bad = wrong.iter().filter_map(|(reason, source)| {
        let text = assess(source);
        println!("{}", text.lines().next().unwrap_or("no answer"));
        (!text.contains("  unknown  ") || !text.contains(reason) || text.contains("  proved  "))
            .then(|| format!("{source}{text}"))
    });
    let bad = bad.collect::<String>();
    assert!(bad.is_empty(), "{bad}");
    println!("{} contracts refused", wrong.len());
    for source in [
        method("t", "s.a", "const R &s", "s.a"),
        method("t", "this->t * 0u + s.a", "const R &s", "s.a"),
        state("this->a == x && old(this->a) == old(this->a)"),
        named(""),
        named("typedef unsigned u32;\n"),
        named("#define U32 unsigned short\n"),
        named("#include <cstdint>\n#include <vector>\nusing u32 = std::uint32_t;\n"),
        named("struct S { unsigned result; };\n"),
        "#include <atomic>\n#include <thread>\n#include <vector>\n//@ ensures result == x\nunsigned f(unsigned x) { return x; }\n".into(),
        // Inside a function the name says nothing about the contract.
        named("static unsigned g(unsigned x) { using u32 = unsigned short; return u32(x); }\n"),
        "const unsigned K = 3u;\nstruct T {\n    unsigned K;\n    //@ returns this->K\n    unsigned f() const { return K; }\n};\n".into(),

    ] {
        let text = assess(&source);
        assert!(text.contains("  proved  "), "{source}\n{text}");
    }
}

/// Every report names what it takes for granted, and about which object.
#[test]
#[ignore = "requires FTLC and AnTT"]
fn conditions_name_their_object() {
    const CONST: &str = "this denotes a live object with initialized fields and stable contents";
    const OWN: &str =
        "this denotes a live object with initialized fields and exclusive access for the call";
    let live = |p: &str| format!("{p} denotes a live, initialized object with stable contents");
    let run = |source: &str, args: &[&str]| -> Value {
        let dir = tempfile::tempdir().unwrap();
        let source = format!("struct S {{ unsigned a, b; }};\n{source}\n");
        fs::write(dir.path().join("case.cpp"), source).unwrap();
        let run = Command::new(env!("CARGO_BIN_EXE_lox"))
            .current_dir(dir.path())
            .args(args)
            .output()
            .unwrap();
        serde_json::from_slice(&run.stdout).unwrap()
    };
    let cases = [
        ("unsigned f(const S &p) { return p.a; }", vec![live("p")]),
        (
            "unsigned f(const S &p, unsigned x) { return x; }",
            vec![live("p")],
        ),
        (
            "unsigned f(const S &p, const S &q) { return p.a - q.b; }",
            vec![live("p"), live("q")],
        ),
        (
            "unsigned f(const unsigned &x) { return x; }",
            vec![live("x")],
        ),
        (
            "unsigned f(const unsigned (&x)[3]) { return x[1]; }",
            vec![live("x")],
        ),
        (
            "using R = const S &;\nunsigned f(R p) { return p.a; }",
            vec![live("p")],
        ),
        ("unsigned f(unsigned x) { return x; }", vec![]),
        ("unsigned f(S p) { return p.a; }", vec![]),
        (
            "struct T { unsigned a; unsigned f(const S &p) const { return a + p.b; } };",
            vec![CONST.into(), live("p")],
        ),
        (
            "struct T { unsigned a; void f(unsigned x) { a = x; } };",
            vec![OWN.into()],
        ),
        (
            "#include <span>\nunsigned f(std::span<const unsigned> v) { unsigned s = 0; for (unsigned x : v) s += x; return s; }",
            vec!["v views initialized storage that stays live throughout the call".into()],
        ),
        // Without a name, by position.
        (
            "unsigned f(const unsigned &) { return 1u; }",
            vec![live("parameter 1")],
        ),
        (
            "unsigned f(const unsigned &, const int &) { return 1u; }",
            vec![live("parameter 1"), live("parameter 2")],
        ),
        (
            "unsigned f(const unsigned &, const unsigned &p) { return p; }",
            vec![live("parameter 1"), live("p")],
        ),
        (
            "unsigned f(unsigned, const unsigned &) { return 1u; }",
            vec![live("parameter 2")],
        ),
        (
            "struct T { unsigned a; unsigned f(const unsigned &) const { return a; } };",
            vec![CONST.into(), live("parameter 1")],
        ),
        // The definition gives the names.
        (
            "unsigned f(const S &p, const S &q);\nunsigned f(const S &q, const S &p) { return q.a - p.b; }",
            vec![live("q"), live("p")],
        ),
        (
            "unsigned f(const unsigned &p);\nunsigned f(const unsigned &) { return 1u; }",
            vec![live("parameter 1")],
        ),
        (
            "unsigned f(const unsigned &);\nunsigned f(const unsigned &p) { return p; }",
            vec![live("p")],
        ),
    ];
    for (source, expected) in cases {
        let report = run(source, &["coverage", "case.cpp", "--json"]);
        assert_eq!(
            report["rows"][0]["assumptions"],
            json!(expected),
            "{source}"
        );
    }
    // An assessment repeats them, next to what the contract requires.
    let source = "//@ requires p.a < 9u\n//@ returns p.a\nunsigned f(const S &p) { return p.a; }";
    let report = run(source, &["assess", "case.cpp", "--json", "--out", "out"]);
    let f = &report["functions"][0];
    assert_eq!(f["verdict"], "proved", "{report}");
    assert_eq!(f["given"], json!(["requires p.a < 9u", live("p")]));
    assert_eq!(f["rule"]["contract"]["domain"], json!([live("p")]));
}

/// Objects that something else can read or change, or that this program does
/// not define.
#[test]
#[ignore = "requires FTLC"]
fn volatile_writable_and_library_objects() {
    refused(&[
        (
            "volatile access",
            "unsigned f(const volatile unsigned &p) { return p; }",
        ),
        (
            "volatile access",
            "unsigned f(volatile unsigned x) { return x; }",
        ),
        (
            "volatile access",
            "unsigned f(const volatile unsigned (&p)[2]) { return p[0]; }",
        ),
        (
            "volatile access",
            "struct S { unsigned a; };\nunsigned f(const volatile S &p) { return p.a; }",
        ),
        (
            "volatile access",
            "struct S { unsigned a; };\nunsigned f(const volatile S &p) { return 1u; }",
        ),
        (
            "volatile local",
            "unsigned f(unsigned x) { volatile unsigned y = x; return y; }",
        ),
        (
            "volatile local",
            "struct S { unsigned a; };\nunsigned f(unsigned x) { volatile S y{x}; return x; }",
        ),
        (
            "only const reference",
            "struct S { unsigned a; };\nunsigned f(S &p) { return p.a; }",
        ),
        (
            "only const reference",
            "unsigned f(unsigned &p) { return p; }",
        ),
        (
            "only const reference",
            "unsigned f(unsigned (&p)[2]) { return p[0]; }",
        ),
        (
            "field of a class or struct of this program",
            "#include <cstdlib>\nunsigned f(const std::div_t &p) { return p.quot; }",
        ),
        (
            "field of a class or struct of this program",
            "#include <cstdlib>\nunsigned f(int x) { std::div_t t{x, x}; return t.quot; }",
        ),
        (
            "expected class or struct",
            "union U { unsigned a; int b; };\nunsigned f(const U &p) { return p.a; }",
        ),
        (
            "expected a direct record member",
            "struct T { union { unsigned a; int b; }; };\nunsigned f(const T &p) { return p.a; }",
        ),
        (
            "nontrivial base, union or destructor",
            "union U { unsigned a; int b; };\nunsigned f(unsigned x) { U u{x}; return u.a; }",
        ),
        (
            "nontrivial base, union or destructor",
            "struct B { unsigned a; };\nstruct T : B { unsigned b; };\nunsigned f(unsigned x) { T t{{x}, x}; return t.b; }",
        ),
        (
            "nontrivial base, union or destructor",
            "struct B { unsigned a = 1u; };\nstruct T : B { unsigned b; T(unsigned x) : b(x) {} };\nunsigned f(unsigned x) { T t(x); return t.b; }",
        ),
        (
            "nontrivial base, union or destructor",
            "unsigned g;\nstruct T { unsigned a; ~T() { g = 1u; } };\nunsigned f(unsigned x) { T t{x}; return t.a; }",
        ),
    ]);
}
