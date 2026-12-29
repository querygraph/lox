//! Declarations and source forms the translator knows. It reads a body one
//! expression at a time, so a property it never asks about would vanish
//! without a trace. Refuse whatever these lists do not name.
use super::*;
use clang::{
    EntityVisitResult as Visit, StorageClass,
    source::SourceRange,
    token::{Token, TokenKind},
};
use std::collections::BTreeSet;

/// No influence on a normal return. A `noreturn` function that returns has
/// undefined behavior, and a `weak` definition can be replaced.
const FUNCTION: &[&str] = &[
    "nodiscard",
    "maybe_unused",
    "unused",
    "deprecated",
    "always_inline",
    "noinline",
    "hot",
    "cold",
    "flatten",
    "no_sanitize",
];
const VARIABLE: &[&str] = &["maybe_unused", "unused"];
/// Fields, constants and shared objects. A declaration can only increase
/// the alignment, and the model has no addresses to compare.
const STORAGE: &[&str] = &["maybe_unused", "unused", "deprecated", "aligned"];
const RECORD: &[&str] = &[
    "final",
    "nodiscard",
    "maybe_unused",
    "unused",
    "deprecated",
    "aligned",
];
const NAME: &[&str] = &["maybe_unused", "unused", "deprecated"];

/// Clang reads the headers of its SDK and FTLC brings its own. They differ
/// in EAGAIN, PATH_MAX and uint_fast16_t, for example. A type or macro
/// from a header is known only if FTLC confirms this meaning.
const TYPES: &[(&str, u8, bool)] = &[
    ("size_t", 64, false),
    ("ptrdiff_t", 64, true),
    ("uintptr_t", 64, false),
    ("intptr_t", 64, true),
    ("uint8_t", 8, false),
    ("uint16_t", 16, false),
    ("uint32_t", 32, false),
    ("uint64_t", 64, false),
    ("int8_t", 8, true),
    ("int16_t", 16, true),
    ("int32_t", 32, true),
    ("int64_t", 64, true),
];
const BUILTIN: &[(&str, u8, bool)] = &[
    ("char", 8, true),
    ("short", 16, true),
    ("int", 32, true),
    ("long", 64, true),
    ("long long", 64, true),
];
const MACROS: &[(&str, &str)] = &[
    ("UINT8_MAX", "255"),
    ("UINT16_MAX", "65535"),
    ("UINT32_MAX", "4294967295u"),
    ("UINT64_MAX", "18446744073709551615u"),
    ("SIZE_MAX", "18446744073709551615u"),
    ("INT8_MAX", "127"),
    ("INT16_MAX", "32767"),
    ("INT32_MAX", "2147483647"),
    ("INT64_MAX", "9223372036854775807"),
];
const TEMPLATES: &[&str] = &[
    "array",
    "span",
    "vector",
    "initializer_list",
    "unique_ptr",
    "atomic",
];

/// A unit that compiles only if the compiler shares our reading of the
/// names above and of the built-in types.
pub fn platform() -> String {
    let mut text = "#include <cstddef>\n#include <cstdint>\n".to_string();
    for (name, bits, sign) in TYPES.iter().chain(BUILTIN) {
        text += &format!(
            "static_assert(sizeof({name}) * 8 == {bits} && (static_cast<{name}>(-1) < static_cast<{name}>(0)) == {sign});\n"
        );
    }
    for (name, value) in MACROS {
        text += &format!("static_assert({name} == {value});\n");
    }
    text
}

/// The last identifier of a possibly qualified name. An attribute that a
/// compiler or a pragma attached has no such tokens.
fn attribute(a: Entity) -> Option<String> {
    match a.get_kind() {
        K::FinalAttr => return Some("final".into()),
        K::AlignedAttr => return Some("aligned".into()),
        K::WarnUnusedResultAttr | K::WarnUnusedAttr => return Some("nodiscard".into()),
        K::UnexposedAttr => (),
        kind => return Some(format!("{kind:?}")),
    }
    let mut name = None;
    for t in a.get_range()?.tokenize() {
        let text = t.get_spelling();
        match t.get_kind() {
            TokenKind::Identifier | TokenKind::Keyword => name = Some(text),
            _ if text == "::" => (),
            _ => break,
        }
    }
    name.map(|s| s.trim_matches('_').to_owned())
}

fn attributes(e: Entity, known: &[&str], what: &str) -> Result<()> {
    let own = e.get_location();
    let mut listed = false;
    for a in e.get_children().into_iter().filter(Entity::is_attribute) {
        listed = true;
        // An implicit attribute can also point at the declared name.
        let written = a.get_range().map(|r| r.get_start()) != own;
        let name = attribute(a)
            .filter(|_| written)
            .with_context(|| format!("implicit attribute on a {what}"))?;
        ensure!(
            known.contains(&name.as_str()),
            "unsupported attribute {name} on a {what}"
        );
    }
    ensure!(
        listed || !e.has_attributes(),
        "implicit attribute on a {what}"
    );
    Ok(())
}

pub fn function(f: Entity) -> Result<()> {
    // The type records a GNU noreturn, the calling convention and variadic
    // arguments. Expect the parameters followed by nothing else.
    let t = f
        .get_type()
        .context("missing function type")?
        .get_canonical_type();
    let shown = t.get_display_name();
    let params = t
        .get_argument_types()
        .context("missing parameter types")?
        .iter()
        .map(Type::get_display_name)
        .collect::<Vec<_>>()
        .join(", ");
    let result = t.get_result_type().context("missing result type")?;
    let suffix = shown
        .strip_prefix(&result.get_display_name())
        .and_then(|s| s.trim_start().strip_prefix(&format!("({params})")))
        .with_context(|| format!("unsupported function type {shown}"))?;
    ensure!(
        suffix
            .split_whitespace()
            .all(|s| matches!(s, "const" | "noexcept" | "&")),
        "unsupported function type {shown}"
    );
    ensure!(
        f.get_kind() == K::FunctionTemplate
            || matches!(
                f.get_storage_class(),
                Some(StorageClass::None | StorageClass::Static | StorageClass::Extern)
            ),
        "unsupported storage class of a function"
    );
    attributes(f, FUNCTION, "function")?;
    for p in f.get_children() {
        if p.get_kind() == K::ParmDecl {
            ensure!(
                p.get_storage_class() == Some(StorageClass::None),
                "unsupported storage class of a parameter"
            );
            attributes(p, VARIABLE, "parameter")?;
        }
    }
    Ok(())
}

pub(super) fn local(item: Entity) -> Result<()> {
    ensure!(
        item.get_kind() == K::VarDecl
            && item.get_tls_kind().is_none()
            && matches!(
                item.get_storage_class(),
                Some(StorageClass::None | StorageClass::Auto)
            ),
        "expected an automatic local"
    );
    attributes(item, VARIABLE, "local")
}

/// A constant, or an object two actors share.
pub fn shared(item: Entity) -> Result<()> {
    ensure!(
        item.get_kind() == K::VarDecl
            && item.is_in_main_file()
            && item.get_tls_kind().is_none()
            && matches!(
                item.get_storage_class(),
                Some(StorageClass::None | StorageClass::Static | StorageClass::Extern)
            ),
        "expected storage of this program, shared by all threads"
    );
    attributes(item, STORAGE, "constant or shared object")
}

pub(super) fn field(f: Entity) -> Result<()> {
    ensure!(
        f.get_kind() == K::FieldDecl && !f.is_bit_field() && !f.is_mutable(),
        "expected a non-mutable data member without a bit-field"
    );
    attributes(f, STORAGE, "field")?;
    let owner = f.get_semantic_parent().context("field without a record")?;
    ensure!(
        owner.is_in_main_file()
            && matches!(
                owner.get_kind(),
                K::ClassDecl | K::StructDecl | K::ClassTemplate
            ),
        "expected a field of a class or struct of this program"
    );
    attributes(owner, RECORD, "record")
}

fn expressions(e: Entity<'_>) -> Vec<Entity<'_>> {
    e.get_children()
        .into_iter()
        .filter(Entity::is_expression)
        .collect()
}

/// Integral arithmetic on literals and named constants. Return those names.
pub(super) fn arithmetic(e: Entity<'_>) -> Result<Vec<Entity<'_>>> {
    let mut names = vec![];
    let mut pending = vec![e];
    while let Some(x) = pending.pop() {
        let children = x.get_children();
        ensure!(
            match x.get_kind() {
                K::IntegerLiteral
                | K::BoolLiteralExpr
                | K::CharacterLiteral
                | K::ParenExpr
                | K::TypeRef
                | K::NamespaceRef
                | K::CStyleCastExpr
                | K::StaticCastExpr
                | K::FunctionalCastExpr
                | K::BinaryOperator
                | K::UnaryOperator
                | K::ConditionalOperator => true,
                // An implicit conversion. Anything else libclang does not
                // name either has other tokens or several operands.
                K::UnexposedExpr => {
                    matches!(children[..], [c] if c.get_range() == x.get_range())
                }
                K::DeclRefExpr => {
                    names.extend(x.get_reference());
                    true
                }
                _ => false,
            },
            "expected a constant arithmetic expression"
        );
        pending.extend(children);
    }
    Ok(names)
}

/// Every declaration that gave the model a word, a type or a value.
struct Names<'a>(Vec<Entity<'a>>);

impl<'a> Names<'a> {
    fn add(&mut self, d: Entity<'a>) -> bool {
        let new = !self.0.contains(&d);
        if new {
            self.0.push(d);
        }
        new
    }

    /// Clang evaluates array bounds, template arguments and enumerators.
    /// The lowering only sees the number.
    fn constant(&mut self, e: Entity<'a>) -> Result<()> {
        let mut pending = arithmetic(e)?;
        while let Some(d) = pending.pop() {
            match d.get_kind() {
                K::NonTypeTemplateParameter => (),
                K::EnumConstantDecl => {
                    self.add(d.get_semantic_parent().context("enumeration")?);
                }
                K::VarDecl => {
                    if self.add(d) {
                        let init = expressions(d).pop().context("missing initializer")?;
                        pending.extend(arithmetic(init)?);
                    }
                }
                _ => bail!("expected a named constant"),
            }
        }
        Ok(())
    }

    fn inspect(&mut self, x: Entity<'a>) -> Result<()> {
        match x.get_kind() {
            K::TypeRef | K::TemplateRef => {
                let Some(d) = x.get_reference() else {
                    return Ok(());
                };
                if d.is_in_main_file() {
                    if matches!(d.get_kind(), K::TypedefDecl | K::TypeAliasDecl) {
                        self.add(d);
                    }
                    return Ok(());
                }
                let name = d.get_name().unwrap_or_default();
                ensure!(
                    match d.get_kind() {
                        K::TypedefDecl | K::TypeAliasDecl => {
                            TYPES.iter().any(|(n, _, _)| *n == name)
                                && d.get_semantic_parent().is_some_and(|p| {
                                    p.get_kind() == K::Namespace
                                        || p == d.get_translation_unit().get_entity()
                                })
                        }
                        K::ClassTemplate =>
                            TEMPLATES.contains(&name.as_str()) && standard_class(d, &name),
                        K::EnumDecl => standard_class(d, "memory_order"),
                        _ => false,
                    },
                    "type {name} comes from a system header, where FTLC may differ"
                );
            }
            // The last expression is the initializer. Others are bounds
            // and template arguments.
            K::VarDecl => {
                let mut parts = expressions(x);
                parts.pop();
                for e in parts {
                    self.constant(e)?;
                }
            }
            K::ParmDecl
            | K::TypedefDecl
            | K::TypeAliasDecl
            | K::EnumConstantDecl
            | K::DeclRefExpr => {
                for e in expressions(x) {
                    self.constant(e)?;
                }
            }
            _ => (),
        }
        Ok(())
    }
}

fn walk<'a>(e: Entity<'a>, mut each: impl FnMut(Entity<'a>) -> Result<bool>) -> Result<()> {
    let mut outcome = Ok(());
    e.visit_children(|d, _| match each(d) {
        Ok(true) => Visit::Recurse,
        Ok(false) => Visit::Continue,
        Err(e) => {
            outcome = Err(e);
            Visit::Break
        }
    });
    outcome
}

/// Check what the lowering of these declarations could not see: pragmas,
/// names from headers, attributes on another declaration of the same
/// entity, and assembly, which can rename or replace any symbol.
pub fn close<'a>(root: Entity<'a>, used: Vec<Entity<'a>>) -> Result<()> {
    let text = used
        .first()
        .and_then(Entity::get_location)
        .and_then(|l| l.get_file_location().file)
        .and_then(|f| f.get_contents())
        .context("missing source text")?;
    pragmas(&text)?;
    let mut names = Names(used);
    let mut next = 0;
    while let Some(&d) = names.0.get(next) {
        next += 1;
        ensure!(d.is_in_main_file(), "constant from a system header");
        if matches!(
            d.get_kind(),
            K::TypedefDecl | K::TypeAliasDecl | K::EnumDecl
        ) {
            attributes(d, NAME, "type name")?;
        }
        names.inspect(d)?;
        walk(d, |x| names.inspect(x).map(|()| true))?;
    }
    let ranges = names
        .0
        .iter()
        .map(|d| span(*d))
        .collect::<Result<Vec<_>>>()?;
    let mut wanted = vec![];
    for d in &names.0 {
        wanted.push(d.get_canonical_entity());
        wanted.extend(d.get_template().map(|t| t.get_canonical_entity()));
    }
    let labels = wanted
        .iter()
        .filter_map(Entity::get_name)
        .collect::<BTreeSet<_>>();
    walk(root, |d| {
        let kind = d.get_kind();
        let main = d.is_in_main_file();
        match kind {
            // FTLC has expanded the macros of the program.
            K::MacroExpansion if main => {
                let name = d.get_name().unwrap_or_default();
                let (at, _) = span(d)?;
                ensure!(
                    MACROS.iter().any(|(n, _)| *n == name)
                        || !ranges.iter().any(|(lo, hi)| (*lo..*hi).contains(&at)),
                    "macro {name} comes from a system header, where FTLC may differ"
                );
            }
            K::FunctionDecl
            | K::Method
            | K::Constructor
            | K::ConversionFunction
            | K::FunctionTemplate
            | K::VarDecl
                if d.get_name().is_some_and(|n| labels.contains(&n))
                    && wanted.contains(&d.get_canonical_entity()) =>
            {
                if kind == K::VarDecl {
                    shared(d)?;
                } else {
                    function(d)?;
                }
            }
            K::AsmStmt | K::MsAsmStmt if main => assembly(d)?,
            K::UnexposedDecl if main => ensure!(
                !d.get_range().is_some_and(|r| {
                    r.tokenize().first().is_some_and(|t| {
                        matches!(t.get_spelling().as_str(), "asm" | "__asm" | "__asm__")
                    })
                }),
                "unsupported file-scope asm"
            ),
            _ => (),
        }
        Ok(main || matches!(kind, K::LinkageSpec | K::UnexposedDecl))
    })
}

/// Directives and labels can rename or replace any symbol, also from a
/// function that nobody calls. Plain instructions cannot.
fn assembly(stmt: Entity) -> Result<()> {
    let tokens = stmt.get_range().context("missing assembly range")?;
    let tokens = tokens.tokenize();
    let text = tokens.iter().map(Token::get_spelling).collect::<Vec<_>>();
    let first = text.iter().position(|t| t == "(").map_or(0, |i| i + 1);
    let template = text[first..]
        .iter()
        .take_while(|t| !matches!(t.as_str(), ":" | "::" | ")"));
    let plain =
        |t: &String| t.starts_with('"') && !t.replace("\\n", "").contains(['.', ':', '=', '\\']);
    ensure!(
        stmt.get_kind() == K::AsmStmt && template.into_iter().all(plain),
        "unsupported directive or label in an assembly statement"
    );
    Ok(())
}

/// Pragmas change declarations without leaving a trace in the tree. FTLC
/// prints those of the program, not those of the system headers.
fn pragmas(text: &str) -> Result<()> {
    ensure!(!text.contains("_Pragma"), "unsupported _Pragma");
    for line in text.lines() {
        let line = line.trim_start();
        let Some(directive) = line.strip_prefix('#').or(line.strip_prefix("%:")) else {
            continue;
        };
        let words = directive.split_whitespace().collect::<Vec<_>>();
        ensure!(
            !words.first().is_some_and(|w| w.starts_with("pragma"))
                || matches!(
                    words.as_slice(),
                    ["pragma", "once"]
                        | ["pragma", "mark" | "region" | "endregion", ..]
                        | ["pragma", "GCC" | "clang", "diagnostic", ..]
                ),
            "unsupported #{}",
            words.join(" ")
        );
    }
    Ok(())
}

fn offset(t: &Token) -> u32 {
    t.get_location().get_file_location().offset
}

fn span(e: Entity) -> Result<(u32, u32)> {
    let r = e.get_range().context("missing source range")?;
    Ok((
        r.get_start().get_file_location().offset,
        r.get_end().get_file_location().offset,
    ))
}

/// libclang omits the initializer of a range-based for, and lists the one
/// of an if like a condition. Nothing may surround the parts we know, from
/// `first` to `last`.
pub(super) fn header(stmt: Entity, first: Entity, last: Entity, body: Entity) -> Result<()> {
    let start = stmt.get_range().context("statement range")?.get_start();
    let end = body.get_range().context("body range")?.get_start();
    let limit = end.get_file_location().offset;
    let tokens = SourceRange::new(start, end)
        .tokenize()
        .into_iter()
        .filter(|t| offset(t) < limit)
        .collect::<Vec<_>>();
    let text = tokens.iter().map(Token::get_spelling).collect::<Vec<_>>();
    let text = text.iter().map(String::as_str).collect::<Vec<_>>();
    let open = match text[..] {
        ["if", "constexpr", "(", ..] => 3,
        ["if" | "while" | "for", "(", ..] => 2,
        _ => bail!("unsupported form of a control statement"),
    };
    let after = span(last)?.1;
    ensure!(
        tokens.get(open).map(offset) == Some(span(first)?.0)
            && tokens.iter().filter(|t| offset(t) >= after).count() == 1
            && text.last() == Some(&")"),
        "unsupported initializer or declaration in a control statement"
    );
    Ok(())
}

/// A C-style or functional cast to a reference can reread the storage of
/// its operand as another type. libclang shows the same type as for a cast
/// to a value, so the written type has to name a value.
pub(super) fn conversion(node: Entity) -> Result<()> {
    let tokens = node.get_range().context("missing cast range")?.tokenize();
    let text = tokens.iter().map(Token::get_spelling).collect::<Vec<_>>();
    let find = |ends: &[&str]| {
        text.iter()
            .position(|t| ends.contains(&t.as_str()))
            .context("unknown cast syntax")
    };
    let written = match node.get_kind() {
        K::CStyleCastExpr => {
            ensure!(
                text.first().is_some_and(|t| t == "("),
                "unknown cast syntax"
            );
            1..find(&[")"])?
        }
        K::FunctionalCastExpr => 0..find(&["(", "{"])?,
        _ => return Ok(()),
    };
    let refs = node
        .get_children()
        .into_iter()
        .filter(|c| c.get_kind() == K::TypeRef)
        .collect::<Vec<_>>();
    for i in written {
        ensure!(
            match tokens[i].get_kind() {
                TokenKind::Identifier => !refs.is_empty(),
                _ => matches!(
                    text[i].as_str(),
                    "bool"
                        | "char"
                        | "short"
                        | "int"
                        | "long"
                        | "signed"
                        | "unsigned"
                        | "const"
                        | "::"
                ),
            },
            "unsupported type in a cast, use static_cast"
        );
    }
    for r in refs {
        ensure!(
            r.get_reference()
                .and_then(|d| d.get_typedef_underlying_type())
                .is_some_and(|t| width(t).is_ok()),
            "unsupported type in a cast, use static_cast"
        );
    }
    Ok(())
}
