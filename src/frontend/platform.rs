//! Clang reads the headers of its SDK, and FTLC brings its own. They differ
//! in EAGAIN, PATH_MAX and uint_fast16_t, for example. A name from a header
//! can be in a model only if both compilers confirm the meaning given here.
use super::{FLAGS, output};
use anyhow::{Context, Result};
use clang::Unsaved;
use std::{io::Write, path::Path, process::Command};

/// The exact type behind each name. Types of the same width still select
/// different overloads and specializations.
pub(super) const TYPES: &[(&str, &str)] = &[
    ("size_t", "unsigned long"),
    ("ptrdiff_t", "long"),
    ("uintptr_t", "unsigned long"),
    ("intptr_t", "long"),
    ("uint8_t", "unsigned char"),
    ("uint16_t", "unsigned short"),
    ("uint32_t", "unsigned"),
    ("uint64_t", "unsigned long"),
    ("int8_t", "signed char"),
    ("int16_t", "short"),
    ("int32_t", "int"),
    ("int64_t", "long"),
];

/// Each macro with its type and value.
pub(super) const MACROS: &[(&str, &str, &str)] = &[
    ("UINT8_MAX", "int", "255"),
    ("UINT16_MAX", "int", "65535"),
    ("UINT32_MAX", "unsigned", "4294967295"),
    ("UINT64_MAX", "unsigned long", "18446744073709551615u"),
    ("SIZE_MAX", "unsigned long", "18446744073709551615u"),
    ("INT8_MAX", "int", "127"),
    ("INT16_MAX", "int", "32767"),
    ("INT32_MAX", "int", "2147483647"),
    ("INT64_MAX", "long", "9223372036854775807"),
];

/// Built-in types, their bits, and whether they have a sign.
const BUILTIN: &[(&str, u8, bool)] = &[
    ("bool", 8, false),
    ("char", 8, true),
    ("short", 16, true),
    ("int", 32, true),
    ("long", 64, true),
    ("long long", 64, true),
];

/// Classes whose `size()` a model can contain.
const SIZED: &[&str] = &[
    "std::array<int, 3>",
    "std::initializer_list<int>",
    "std::span<int>",
    "std::span<int, 3>",
    "std::vector<int>",
];

/// Macros of FTLC's headers that a program can use and Apple's headers do
/// not define. Clang could not read such a program without them.
const EXTRA: [(&str, &str); 5] = [
    ("fcntl.h", "O_DIRECT"),
    ("fcntl.h", "POSIX_FADV_DONTNEED"),
    ("fcntl.h", "POSIX_FADV_WILLNEED"),
    ("sys/mman.h", "MADV_HUGEPAGE"),
    ("sys/mman.h", "MAP_FIXED_NOREPLACE"),
];

/// A unit that compiles only if a compiler shares our reading.
pub(super) fn assertions(extra: &[Extra]) -> String {
    let mut text = String::new();
    for header in [
        "array",
        "cstddef",
        "cstdint",
        "initializer_list",
        "span",
        "vector",
    ] {
        text += &format!("#include <{header}>\n");
    }
    for (name, ty) in TYPES {
        text +=
            &format!("static_assert(__is_same({name}, {ty}) && __is_same(std::{name}, {ty}));\n");
    }
    for (name, ty, value) in MACROS {
        text +=
            &format!("static_assert(__is_same(decltype({name}), {ty}) && {name} == {value});\n");
    }
    for (name, bits, sign) in BUILTIN {
        text += &format!(
            "static_assert(sizeof({name}) * 8 == {bits} && (static_cast<{name}>(-1) < static_cast<{name}>(0)) == {sign});\n"
        );
    }
    for name in SIZED {
        text += &format!(
            "static_assert(__is_same(decltype(std::declval<{name}&>().size()), unsigned long));\n"
        );
    }
    for x in extra {
        text += &format!(
            "#include <{}>\nstatic_assert({} == {});\n",
            x.header, x.name, x.value
        );
    }
    text
}

pub(super) struct Extra {
    header: &'static str,
    name: &'static str,
    value: u64,
}

impl Extra {
    /// The definition Clang needs to read this text.
    pub(super) fn flag(&self, text: &str) -> Option<String> {
        text.contains(&format!("#include <{}>", self.header))
            .then(|| format!("-D{}={}", self.name, self.value))
    }
}

/// Ask FTLC for the values on its target. It evaluates the conditions of
/// its preprocessor itself, so nothing here depends on the host.
pub(super) fn extra(ftlc: &Path) -> Result<Vec<Extra>> {
    if !cfg!(target_os = "macos") {
        return Ok(vec![]);
    }
    let mut text = String::new();
    for (header, name) in EXTRA {
        text += &format!("#include <{header}>\n");
        for bit in 0..32 {
            text += &format!("#if ({name} >> {bit}) & 1\nlox_bit {name} {bit}\n#endif\n");
        }
    }
    let mut file = tempfile::NamedTempFile::new()?;
    file.write_all(text.as_bytes())?;
    let answer = output(
        Command::new(ftlc)
            .args(FLAGS)
            .args(["-E", "-x", "c++", "-"])
            .stdin(file.reopen()?),
    )
    .context("FTLC does not give the values of its macros")?;
    let answer = String::from_utf8(answer)?;
    let mut found = EXTRA.map(|(header, name)| Extra {
        header,
        name,
        value: 0,
    });
    for line in answer.lines() {
        if let ["lox_bit", name, bit] = line.split_whitespace().collect::<Vec<_>>()[..] {
            let macros = found.iter_mut().find(|x| x.name == name);
            macros.context("unknown macro")?.value |= 1 << bit.parse::<u32>()?;
        }
    }
    Ok(found.into())
}

/// Only libclang sees this file. It takes an absolute path as it is.
const HEADER: &str = "/lox/platform.h";

const APPLE: &str = include_str!("apple.h");

/// Let Clang read these declarations before anything else.
pub fn prelude(flags: &mut Vec<String>) -> Option<Unsaved> {
    cfg!(target_os = "macos").then(|| {
        flags.extend(["-include".to_string(), HEADER.to_string()]);
        Unsaved::new(HEADER, APPLE)
    })
}

const INTERNAL: &str = "__builtin_ftl_";

/// Functions only FTLC has. Its vector macros expand to them on x64. Clang
/// needs a declaration to read the rest of the unit. It gives them no
/// meaning, and `internal` refuses each function that calls one.
pub(super) fn internals(text: &str, flags: &mut Vec<String>) -> Option<Unsaved> {
    const PATH: &str = "/lox/internal.h";
    let names = text.match_indices(INTERNAL).map(|(at, _)| {
        let rest = &text[at..];
        let end = rest.find(|c: char| !c.is_ascii_alphanumeric() && c != '_');
        &rest[..end.unwrap_or(rest.len())]
    });
    let names = names.collect::<std::collections::BTreeSet<_>>();
    if names.is_empty() {
        return None;
    }
    let text = names
        .iter()
        .map(|name| format!("extern \"C\" void {name}(...);\n"))
        .collect::<String>();
    flags.extend(["-include".to_string(), PATH.to_string()]);
    Some(Unsaved::new(PATH, text))
}

pub(super) fn internal(f: clang::Entity) -> Result<()> {
    let mut found = None;
    f.visit_children(|x, _| {
        let name = x.get_reference().and_then(|d| d.get_name());
        match name.filter(|n| n.starts_with(INTERNAL)) {
            Some(name) => {
                found = Some(name);
                clang::EntityVisitResult::Break
            }
            None => clang::EntityVisitResult::Recurse,
        }
    });
    if let Some(name) = found {
        anyhow::bail!("{name} is internal to FTLC and has no model");
    }
    Ok(())
}
