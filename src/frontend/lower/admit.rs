//! Declarations and source forms the translator knows. It reads a body one
//! expression at a time, so a property it never asks about would vanish
//! without a trace. Refuse whatever these lists do not name.
use super::*;
use clang::{
    StorageClass,
    source::SourceRange,
    token::{Token, TokenKind},
};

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
pub(super) const RECORD: &[&str] = &[
    "final",
    "nodiscard",
    "maybe_unused",
    "unused",
    "deprecated",
    "aligned",
];
pub(super) const NAME: &[&str] = &["maybe_unused", "unused", "deprecated"];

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

pub(super) fn attributes(e: Entity, known: &[&str], what: &str) -> Result<()> {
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

/// Does this enumeration have all values of its underlying type?
pub(super) fn fixed(d: Entity) -> bool {
    let tokens = d.get_range().map(|r| r.tokenize()).unwrap_or_default();
    let mut depth = 0;
    let mut named = d.is_scoped();
    for t in tokens {
        match t.get_spelling().as_str() {
            "[" | "(" => depth += 1,
            "]" | ")" => depth -= 1,
            "{" | ";" => break,
            ":" if depth == 0 => named = true,
            _ => (),
        }
    }
    named
}

/// The statement behind an attribute that only advises the compiler.
/// libclang does not list such an attribute.
pub(super) fn advised(stmt: Entity<'_>) -> Result<Entity<'_>> {
    let [inner] = stmt.get_children()[..] else {
        bail!("unsupported statement")
    };
    let limit = span(inner)?.0;
    let tokens = stmt.get_range().context("statement range")?.tokenize();
    let before = tokens.iter().take_while(|t| offset(t) < limit);
    let text = before.map(Token::get_spelling).collect::<String>();
    ensure!(
        matches!(
            text.as_str(),
            "[[fallthrough]]" | "[[likely]]" | "[[unlikely]]"
        ),
        "unsupported statement"
    );
    Ok(inner)
}

pub(super) fn offset(t: &Token) -> u32 {
    t.get_location().get_file_location().offset
}

pub(super) fn span(e: Entity) -> Result<(u32, u32)> {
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
        ["if" | "while" | "for" | "switch", "(", ..] => 2,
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
                .is_some_and(|d| d.get_kind() == K::EnumDecl
                    || d.get_typedef_underlying_type()
                        .is_some_and(|t| width(t).is_ok())),
            "unsupported type in a cast, use static_cast"
        );
    }
    Ok(())
}
