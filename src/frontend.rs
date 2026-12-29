//! FTLC compiles the original translation unit. Its -E output determines
//! which target branches and user macros Clang sees during typed extraction.
use anyhow::{Context, Result, ensure};
use clang::{Clang, Entity, EntityKind as K, Index, Unsaved, diagnostic::Severity};
use std::{env, fs, path::Path, process::Command};

pub const FLAGS: [&str; 2] = ["-std=c++23", "-O3"];

pub fn output(cmd: &mut Command) -> Result<Vec<u8>> {
    let child = cmd
        .output()
        .with_context(|| format!("could not run {cmd:?}"))?;
    ensure!(
        child.status.success(),
        "{cmd:?} exited with {}\n{}",
        child.status,
        String::from_utf8_lossy(&child.stderr)
    );
    Ok(child.stdout)
}

pub fn compile(ftlc: &Path, path: &Path, obj: &Path, generated: bool) -> Result<String> {
    compile_in(ftlc, path, obj, generated, None)
}

pub fn compile_in(
    ftlc: &Path,
    path: &Path,
    obj: &Path,
    generated: bool,
    search: Option<&Path>,
) -> Result<String> {
    let invoke = |mode: &str| {
        let mut cmd = Command::new(ftlc);
        cmd.args(FLAGS).arg(mode);
        if let Some(root) = search {
            cmd.arg("-I").arg(root);
        }
        // FTLC embeds the source path. Stdin keeps generated units reproducible.
        if generated {
            cmd.args(["-x", "c++", "-"]).stdin(fs::File::open(path)?);
        } else {
            if path
                .extension()
                .is_some_and(|s| matches!(s.to_str(), Some("h" | "hh" | "hpp" | "hxx")))
            {
                cmd.args(["-x", "c++"]);
            }
            cmd.arg(path);
        }
        if mode == "-c" {
            // The Intel Rox runner writes the object on the host. Resolve
            // relative --out paths here, before the object exists.
            cmd.arg("-o").arg(std::path::absolute(obj)?);
        }
        output(&mut cmd)
    };
    let text = invoke("-E")?;
    invoke("-c")?;
    ensure!(
        fs::metadata(obj)?.len() > 0 && invoke("-E")? == text,
        "FTLC unit missing or input changed during build"
    );
    Ok(String::from_utf8(text)?)
}

mod lower;
pub use lower::{
    Input, Obligation, Translation, admit, analyze, for_rules, instance, inventory, standard_class,
};

fn find<'a>(scope: Entity<'a>, target: &str, found: &mut Vec<Entity<'a>>) {
    for child in scope
        .get_children()
        .into_iter()
        .filter(|c| c.is_in_main_file())
    {
        match child.get_kind() {
            K::FunctionDecl | K::Method
                if child.is_definition() && crate::cpp::name(child) == target =>
            {
                found.push(child)
            }
            K::Namespace
            | K::ClassDecl
            | K::ClassTemplate
            | K::StructDecl
            | K::UnionDecl
            | K::LinkageSpec
            | K::UnexposedDecl => find(child, target, found),
            _ => (),
        }
    }
}

/// Ask both compilers to confirm the header names and type widths the
/// translator relies on, without executing anything from a translation
/// unit or the project being checked. FTLC's built-in POSIX headers can
/// also provide macros absent from the host SDK.
pub fn check_platform(clang: &Clang, ftlc: &Path) -> Result<()> {
    let mut text = admit::platform();
    if cfg!(target_os = "macos") {
        text += "#include <fcntl.h>\n#include <sys/mman.h>\nstatic_assert(O_DIRECT == 65536 && MADV_HUGEPAGE == 14);\n";
    }
    parse(clang, &text, |_, _| Ok(())).context("Clang does not confirm the platform")?;
    let mut file = tempfile::NamedTempFile::new()?;
    std::io::Write::write_all(&mut file, text.as_bytes())?;
    output(
        Command::new(ftlc)
            .args(FLAGS)
            .args(["-fsyntax-only", "-x", "c++", "-"])
            .stdin(file.reopen()?),
    )
    .context("FTLC does not confirm the platform")?;
    Ok(())
}

pub fn flags() -> Result<Vec<String>> {
    let driver = env::var_os("CLANGXX").unwrap_or_else(|| "clang++".into());
    let resource = String::from_utf8(output(Command::new(driver).arg("-print-resource-dir"))?)?;
    let mut flags = vec![
        "-std=c++23".to_string(),
        // The parser has a small stack.
        "-fbracket-depth=256".into(),
        "-resource-dir".into(),
        resource.trim().to_string(),
    ];
    if cfg!(target_os = "macos") {
        let sdk = String::from_utf8(output(Command::new("xcrun").arg("--show-sdk-path"))?)?;
        flags.extend(["-isysroot".to_string(), sdk.trim().to_string()]);
    }
    Ok(flags)
}

pub fn parse<T>(
    clang: &Clang,
    text: &str,
    inspect: impl FnOnce(Entity<'_>, &str) -> Result<T>,
) -> Result<T> {
    let mut flags = flags()?;
    if cfg!(target_os = "macos") {
        if text.contains("#include <fcntl.h>") {
            flags.push("-DO_DIRECT=65536".into());
        }
        if text.contains("#include <sys/mman.h>") {
            flags.push("-DMADV_HUGEPAGE=14".into());
        }
    }
    // FTLC lists its built-in immintrin header even on scalar ARM builds.
    let text = if cfg!(target_arch = "aarch64") {
        text.replace("\n#include <immintrin.h>\n", "\n\n")
    } else {
        text.to_string()
    };
    // libclang takes C strings. It would not see the rest of the text.
    ensure!(!text.contains('\0'), "NUL character in the source");
    let index = Index::new(clang, false, false);
    let file = Unsaved::new("lox.cpp", &text);
    // Macros left in the text come from system headers. Compilers attach
    // attributes the source does not show.
    let tu = index
        .parser("lox.cpp")
        .arguments(&flags)
        .detailed_preprocessing_record(true)
        .visit_implicit_attributes(true)
        .unsaved(&[file])
        .parse()
        .context("Clang parse failed")?;
    for d in tu.get_diagnostics() {
        ensure!(d.get_severity() < Severity::Error, "Clang: {d}");
    }
    inspect(tu.get_entity(), &text)
}

pub fn select(root: Entity<'_>, targets: &[String]) -> Result<Vec<Translation>> {
    let mut result = Vec::new();
    for target in targets {
        let mut found = Vec::new();
        if target.contains('<') {
            found.extend(
                crate::outline::functions(root)
                    .into_iter()
                    .filter(|d| crate::outline::identifier(*d) == *target),
            );
        } else {
            find(root, target, &mut found);
        }
        ensure!(
            found.len() == 1,
            "{target} has {} definitions, expected one",
            found.len()
        );
        let t = analyze(found[0]).with_context(|| format!("cannot model {target}"))?;
        let f = &t.code;
        ensure!(
            f.name
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_')
                && !result.iter().any(|p: &Translation| p.code.name == f.name),
            "invalid or duplicate export {}",
            f.name
        );
        result.push(t);
    }
    Ok(result)
}
