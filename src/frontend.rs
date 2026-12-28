//! FTLC compiles the original translation unit. Its -E output determines
//! which target branches and user macros Clang sees during typed extraction.
use anyhow::{Context, Result, bail, ensure};
use clang::{
    Clang, Entity, EntityKind as K, EvaluationResult as Value, Index, Type, TypeKind, Unsaved,
    diagnostic::Severity,
};
use lox::{
    ir::{Expr, Function},
    layout::word,
    ops::{binary, convert},
};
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
    let invoke = |mode: &str| {
        let mut cmd = Command::new(ftlc);
        cmd.args(FLAGS).arg(mode);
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

fn width(t: Type) -> Result<u8> {
    let t = t.get_canonical_type();
    ensure!(!t.is_volatile_qualified(), "volatile access");
    match t.get_kind() {
        TypeKind::Bool => Ok(1),
        TypeKind::UInt | TypeKind::ULong | TypeKind::ULongLong => {
            let n = (t
                .get_sizeof()
                .map_err(|_| anyhow::anyhow!("incomplete type"))?
                * 8) as u8;
            ensure!(word(n), "unsupported width {n}");
            Ok(n)
        }
        _ => bail!("unsupported type {}", t.get_display_name()),
    }
}

type Bindings<'a> = Vec<(Entity<'a>, Expr)>;

struct Lower<'a> {
    stack: Vec<Entity<'a>>,
    budget: std::cell::Cell<usize>,
}

impl<'a> Lower<'a> {
    fn expression(&self, node: Entity<'a>, args: &[(Entity<'a>, Expr)]) -> Result<Expr> {
        let budget = self.budget.get();
        ensure!(budget > 0, "word expression is too large");
        self.budget.set(budget - 1);
        let kind = node.get_kind();
        let t = node.get_type().context("expression without type")?;
        if kind == K::DeclRefExpr
            && let Some(r) = node.get_reference()
            && let Some((v, _)) = r.get_enum_constant_value()
        {
            let bits = (t.get_sizeof().unwrap_or(0) * 8) as u8;
            ensure!(word(bits) && v >= 0, "unsupported enum constant");
            return Ok(Expr::lit(bits, v as u64));
        }
        if kind == K::IntegerLiteral || kind == K::BoolLiteralExpr {
            let value = match node.evaluate() {
                Some(Value::UnsignedInteger(x)) => x,
                Some(Value::SignedInteger(x)) if x >= 0 => x as u64,
                _ => bail!("invalid literal"),
            };
            let bits = if kind == K::BoolLiteralExpr {
                1
            } else {
                (t.get_sizeof().unwrap_or(0) * 8) as u8
            };
            ensure!(bits == 1 || word(bits), "unsupported literal width");
            return Ok(Expr::lit(bits, value));
        }
        let n = width(t)?;
        let children: Vec<_> = node
            .get_children()
            .into_iter()
            .filter(|e| e.get_kind() != K::TypeRef)
            .collect();
        let read = |e: &Entity<'a>| self.expression(*e, args);
        match (kind, children.as_slice()) {
            (K::DeclRefExpr, _) => {
                let r = node.get_reference().context("unresolved reference")?;
                if let Some((_, x)) = args.iter().rev().find(|(a, _)| *a == r) {
                    ensure!(x.bits == n, "inconsistent binding");
                    return Ok(x.clone());
                }
                if r.get_kind() == K::VarDecl
                    && t.get_canonical_type().is_const_qualified()
                    && r.get_semantic_parent() == Some(r.get_translation_unit().get_entity())
                {
                    let init: Vec<_> = r
                        .get_children()
                        .into_iter()
                        .filter(|e| e.get_kind() != K::TypeRef)
                        .collect();
                    if let [value] = init.as_slice() {
                        // Only implicit promotions of a literal. Never follow
                        // references through arbitrary global initializers.
                        let mut leaf = *value;
                        while leaf.get_kind() == K::UnexposedExpr {
                            let [child] = leaf.get_children()[..] else {
                                bail!("expected literal initializer");
                            };
                            leaf = child;
                        }
                        ensure!(
                            matches!(leaf.get_kind(), K::IntegerLiteral | K::BoolLiteralExpr),
                            "expected literal initializer"
                        );
                        return Ok(convert(n, self.expression(*value, &[])?));
                    }
                }
                bail!("unsupported reference {}", r.get_name().unwrap_or_default())
            }
            (
                K::UnexposedExpr
                | K::ParenExpr
                | K::CStyleCastExpr
                | K::StaticCastExpr
                | K::FunctionalCastExpr,
                [x],
            ) => {
                ensure!(
                    kind != K::UnexposedExpr || node.get_range() == x.get_range(),
                    "unrecognized conversion"
                );
                Ok(convert(n, read(x)?))
            }
            (K::BinaryOperator, [x, y]) => {
                let lo = x
                    .get_range()
                    .context("missing left operand")?
                    .get_end()
                    .get_file_location()
                    .offset;
                let hi = y
                    .get_range()
                    .context("missing right operand")?
                    .get_start()
                    .get_file_location()
                    .offset;
                let ops: Vec<_> = node
                    .get_range()
                    .context("no operator range")?
                    .tokenize()
                    .into_iter()
                    .filter(|t| (lo..hi).contains(&t.get_location().get_file_location().offset))
                    .collect();
                ensure!(ops.len() == 1, "ambiguous binary operator");
                binary(&ops[0].get_spelling(), n, read(x)?, read(y)?).map_err(anyhow::Error::msg)
            }
            (K::UnaryOperator, [x]) => {
                let tokens = node.get_range().context("no unary range")?.tokenize();
                let op = tokens
                    .first()
                    .context("empty unary expression")?
                    .get_spelling();
                let a = read(x)?;
                if op == "-" && a.bits == n && word(n) {
                    return Ok(Expr::app(n, &format!("sub{n}"), vec![Expr::lit(n, 0), a]));
                }
                ensure!(
                    matches!(op.as_str(), "!" | "~") && a.bits == n,
                    "unsupported unary operator {op}"
                );
                Ok(Expr::app(n, &format!("inv{n}"), vec![a]))
            }
            (K::ConditionalOperator, [c, x, y]) => {
                let (c, x, y) = (read(c)?, read(x)?, read(y)?);
                ensure!(
                    c.bits == 1 && x.bits == n && y.bits == n,
                    "inconsistent conditional"
                );
                Ok(Expr::app(n, "choose", vec![c, x, y]))
            }
            (K::CallExpr, [callee, ..]) => {
                let mut direct = *callee;
                while direct.get_kind() == K::UnexposedExpr {
                    let [child] = direct.get_children()[..] else {
                        bail!("unrecognized call conversion")
                    };
                    direct = child;
                }
                ensure!(
                    direct.get_kind() == K::DeclRefExpr,
                    "indirect or instance call"
                );
                let def = direct
                    .get_reference()
                    .and_then(|f| f.get_definition())
                    .context("call without a definition")?;
                ensure!(
                    def.is_in_main_file()
                        && matches!(def.get_kind(), K::FunctionDecl | K::Method)
                        && !self.stack.contains(&def)
                        && self.stack.len() < 32,
                    "external, recursive or deep call"
                );
                let actuals = node
                    .get_arguments()
                    .context("call arguments")?
                    .iter()
                    .map(read)
                    .collect::<Result<Vec<_>>>()?;
                let mut stack = self.stack.clone();
                stack.push(def);
                let inner = Lower {
                    stack,
                    budget: std::cell::Cell::new(self.budget.get()),
                };
                let function = inner.lower(def, Some(actuals))?;
                self.budget.set(inner.budget.get());
                ensure!(function.body.bits == n, "call result width");
                Ok(function.body)
            }
            _ => bail!("unsupported expression {kind:?}"),
        }
    }

    fn block(&self, stmts: &[Entity<'a>], mut bindings: Bindings<'a>) -> Result<Expr> {
        for (idx, stmt) in stmts.iter().enumerate() {
            let children = stmt.get_children();
            let tail = &stmts[idx + 1..];
            match stmt.get_kind() {
                K::NullStmt => (),
                K::DeclStmt => {
                    for item in children {
                        ensure!(
                            item.get_kind() == K::VarDecl
                                && matches!(
                                    item.get_storage_class(),
                                    Some(clang::StorageClass::None)
                                        | Some(clang::StorageClass::Auto)
                                ),
                            "expected an automatic local"
                        );
                        let bits = width(item.get_type().context("variable type")?)?;
                        let values = item
                            .get_children()
                            .into_iter()
                            .filter(|x| x.get_kind() != K::TypeRef)
                            .collect::<Vec<_>>();
                        let [x] = values[..] else {
                            bail!("expected one initializer")
                        };
                        let value = self.expression(x, &bindings)?;
                        ensure!(bits == value.bits, "local width");
                        bindings.push((item, value));
                    }
                }
                K::ReturnStmt => {
                    ensure!(tail.is_empty(), "statements after return");
                    let [x] = children[..] else {
                        bail!("expected a return value")
                    };
                    return self.expression(x, &bindings);
                }
                K::CompoundStmt if tail.is_empty() => return self.block(&children, bindings),
                K::IfStmt => {
                    let (cond, yes, no) = match children.as_slice() {
                        [c, y] if !tail.is_empty() => (*c, *y, tail),
                        [c, y, n] if tail.is_empty() => (*c, *y, std::slice::from_ref(n)),
                        _ => bail!("expected two terminating branches"),
                    };
                    let c = self.expression(cond, &bindings)?;
                    let yes = self.block(&[yes], bindings.clone())?;
                    let no = self.block(no, bindings)?;
                    ensure!(
                        c.bits == 1 && yes.bits == no.bits,
                        "inconsistent branch types"
                    );
                    return Ok(Expr::app(yes.bits, "choose", vec![c, yes, no]));
                }
                k => bail!("unsupported statement {k:?}"),
            }
        }
        bail!("missing return")
    }

    fn lower(&self, f: Entity<'a>, actuals: Option<Vec<Expr>>) -> Result<Function> {
        ensure!(
            !f.is_variadic() && (f.get_kind() != K::Method || f.is_static_method()),
            "expected free or static function"
        );
        let args = f.get_arguments().context("missing arguments")?;
        ensure!(!args.is_empty(), "expected at least one argument");
        let inputs = args
            .iter()
            .map(|x| width(x.get_type().context("missing type")?))
            .collect::<Result<Vec<_>>>()?;
        let block = f
            .get_children()
            .into_iter()
            .find(|x| x.get_kind() == K::CompoundStmt)
            .context("missing body")?;
        let actuals = actuals.unwrap_or_else(|| {
            inputs
                .iter()
                .enumerate()
                .map(|(i, n)| Expr::arg(*n, i))
                .collect()
        });
        ensure!(
            inputs.iter().copied().eq(actuals.iter().map(|e| e.bits)),
            "argument count or type mismatch"
        );
        let body = self.block(
            &block.get_children(),
            args.into_iter().zip(actuals).collect(),
        )?;
        ensure!(
            body.bits == width(f.get_result_type().context("no return type")?)?,
            "unknown return conversion"
        );
        let (file, line, _) = f
            .get_location()
            .context("missing source location")?
            .get_presumed_location();
        let file = if file == "<stdin>" {
            "generated.cpp"
        } else {
            &file
        };
        Ok(Function {
            name: f.get_name().context("missing name")?,
            inputs,
            body,
            location: format!("{file}:{line}"),
        })
    }
}

pub fn function(f: Entity) -> Result<Function> {
    Lower {
        stack: vec![f],
        budget: std::cell::Cell::new(16384),
    }
    .lower(f, None)
}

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
            | K::StructDecl
            | K::UnionDecl
            | K::LinkageSpec
            | K::UnexposedDecl => find(child, target, found),
            _ => (),
        }
    }
}

/// FTLC's built-in POSIX headers can provide macros absent from the host
/// SDK. Ask FTLC to validate the compatibility values, without executing
/// anything from a translation unit or the project being checked.
pub fn check_platform(ftlc: &Path) -> Result<()> {
    if cfg!(target_os = "macos") {
        let mut file = tempfile::NamedTempFile::new()?;
        std::io::Write::write_all(&mut file, b"#include <fcntl.h>\n#include <sys/mman.h>\nstatic_assert(O_DIRECT == 65536 && MADV_HUGEPAGE == 14);\n")?;
        output(
            Command::new(ftlc)
                .args(FLAGS)
                .args(["-fsyntax-only", "-x", "c++", "-"])
                .stdin(file.reopen()?),
        )?;
    }
    Ok(())
}

pub fn flags() -> Result<Vec<String>> {
    let driver = env::var_os("CLANGXX").unwrap_or_else(|| "clang++".into());
    let resource = String::from_utf8(output(Command::new(driver).arg("-print-resource-dir"))?)?;
    let mut flags = vec![
        "-std=c++23".to_string(),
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
    let index = Index::new(clang, false, false);
    let file = Unsaved::new("lox.cpp", &text);
    let tu = index
        .parser("lox.cpp")
        .arguments(&flags)
        .unsaved(&[file])
        .parse()
        .context("Clang parse failed")?;
    for d in tu.get_diagnostics() {
        ensure!(d.get_severity() < Severity::Error, "Clang: {d}");
    }
    inspect(tu.get_entity(), &text)
}

pub fn extract(root: Entity<'_>, targets: &[String]) -> Result<Vec<Function>> {
    let mut result = Vec::new();
    for target in targets {
        let mut found = Vec::new();
        find(root, target, &mut found);
        ensure!(
            found.len() == 1,
            "{target} has {} definitions, expected one",
            found.len()
        );
        let f = function(found[0]).with_context(|| format!("cannot model {target}"))?;
        ensure!(
            f.name
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_')
                && !result.iter().any(|p: &Function| p.name == f.name),
            "invalid or duplicate export {}",
            f.name
        );
        result.push(f);
    }
    Ok(result)
}
