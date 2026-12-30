//! Everything that took part in a model. A program asks its library many
//! questions before it runs: which overload or specialization fits, or how
//! long an array is. Clang has asked its own library, and the one of FTLC can
//! answer differently. So account for each name in the declarations behind a
//! model, and in those that competed with them. Refuse a name that neither
//! the program nor a list explains.
use super::{
    admit::{NAME, RECORD, attributes, function, offset, shared, span},
    *,
};
use crate::{
    frontend::platform::{MACROS, TYPES},
    outline::local,
};
use clang::{
    EntityVisitResult as Visit,
    source::SourceRange,
    token::{Token, TokenKind},
};
use std::collections::{BTreeMap, BTreeSet};

/// Classes from headers that the translator knows.
const TEMPLATES: &[&str] = &[
    "array",
    "span",
    "vector",
    "initializer_list",
    "unique_ptr",
    "atomic",
];

/// Attributes of a function that Clang did not choose. None of them has an
/// influence on that choice.
const PASSED: &[&str] = &[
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
    "noreturn",
    "format",
];

fn callable(d: Entity) -> bool {
    matches!(
        d.get_kind(),
        K::FunctionDecl
            | K::Method
            | K::Constructor
            | K::Destructor
            | K::ConversionFunction
            | K::FunctionTemplate
    )
}

fn class(d: Entity) -> bool {
    matches!(
        d.get_kind(),
        K::ClassDecl
            | K::StructDecl
            | K::UnionDecl
            | K::ClassTemplate
            | K::ClassTemplatePartialSpecialization
    )
}

/// The class around a member.
fn owner(d: Entity<'_>) -> Option<Entity<'_>> {
    d.get_semantic_parent().filter(|p| class(*p))
}

fn position(e: Entity) -> Result<u32> {
    let at = e.get_location().context("missing source location")?;
    Ok(at.get_file_location().offset)
}

fn expressions(e: Entity<'_>) -> Vec<Entity<'_>> {
    e.get_children()
        .into_iter()
        .filter(Entity::is_expression)
        .collect()
}

/// A step of integral arithmetic on literals and named constants.
fn calculates(x: Entity) -> bool {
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
        | K::ConditionalOperator
        | K::DeclRefExpr => true,
        // An implicit conversion. Anything else libclang does not name
        // either has other tokens or several operands.
        K::UnexposedExpr => {
            matches!(x.get_children()[..], [c] if c.get_range() == x.get_range())
        }
        _ => false,
    }
}

/// Check that an expression is such arithmetic, and return its names.
pub(super) fn arithmetic(e: Entity<'_>) -> Result<Vec<Entity<'_>>> {
    let mut names = vec![];
    let mut pending = vec![e];
    while let Some(x) = pending.pop() {
        ensure!(calculates(x), "expected a constant arithmetic expression");
        if x.get_kind() == K::DeclRefExpr {
            names.extend(x.get_reference());
        }
        pending.extend(x.get_children());
    }
    Ok(names)
}

/// Does FTLC confirm this type from a header?
fn listed(d: Entity) -> bool {
    let name = d.get_name().unwrap_or_default();
    TYPES.iter().any(|(n, _)| *n == name)
        && d.get_semantic_parent().is_some_and(|p| {
            // glibc declares some of them inside extern "C".
            matches!(p.get_kind(), K::Namespace | K::LinkageSpec)
                || p == d.get_translation_unit().get_entity()
        })
}

fn foreign(what: &str, name: &str) -> String {
    format!("{what} {name} comes from a system header, where FTLC may differ")
}

/// Find the declarations of the program outside of functions.
fn declared<'a>(scope: Entity<'a>, found: &mut BTreeMap<String, Vec<Entity<'a>>>) {
    for d in scope.get_children().into_iter().filter(|d| local(*d)) {
        // libclang has no kind for a concept.
        let known = d.is_declaration() || d.get_kind() == K::NotImplemented;
        if let Some(name) = d.get_name().filter(|_| known) {
            found.entry(name).or_default().push(d);
        }
        if class(d)
            || matches!(
                d.get_kind(),
                K::Namespace | K::LinkageSpec | K::UnexposedDecl | K::FriendDecl
            )
        {
            declared(d, found);
        }
    }
}

/// The tokens of a declaration up to its body, and where that one starts.
/// The initializers of a constructor or a field belong to the body.
fn head(d: Entity<'_>) -> Result<(Vec<Token<'_>>, u32)> {
    let range = d.get_range().context("missing source range")?;
    let name = position(d)?;
    let members = d.get_children().into_iter();
    let body = if callable(d) {
        members.into_iter().find(Entity::is_statement)
    } else if class(d) {
        let mut members = members.filter(Entity::is_declaration);
        members.find(|c| span(*c).is_ok_and(|(start, _)| start > name))
    } else {
        None
    };
    let stop = body.and_then(|b| b.get_range());
    let stop = stop.map_or(range.get_end(), |r| r.get_start());
    let mut end = stop.get_file_location().offset;
    let mut tokens = SourceRange::new(range.get_start(), stop).tokenize();
    tokens.retain(|t| offset(t) < end);
    ensure!(
        tokens.iter().any(|t| offset(t) == name),
        "declaration without its name"
    );
    let after = |t: &Token| offset(t) > name;
    let constructor = [Some(d.get_kind()), d.get_template_kind()].contains(&Some(K::Constructor));
    let marks: &[&str] = match d.get_kind() {
        K::FieldDecl => &["=", "{"],
        _ if constructor => &[":"],
        _ => &[],
    };
    let mut depth = 0;
    let cut = if class(d) {
        // Nothing between the first brace and the first member has another.
        tokens
            .iter()
            .rposition(|t| after(t) && t.get_spelling() == "{")
    } else {
        tokens.iter().position(|t| {
            let text = t.get_spelling();
            let found = after(t) && depth == 0 && marks.contains(&text.as_str());
            match text.as_str() {
                "(" | "[" | "{" => depth += 1,
                ")" | "]" | "}" => depth -= 1,
                _ => (),
            }
            found
        })
    };
    if let Some(i) = cut {
        end = offset(&tokens[i]);
        tokens.truncate(i);
    }
    Ok((tokens, end))
}

/// The attributes in a declaration, and the tokens of their lists. libclang
/// does not show an attribute that belongs to a type.
fn lists(tokens: &[Token], words: &[String]) -> (Vec<String>, BTreeSet<usize>) {
    let (mut names, mut inside) = (vec![], BTreeSet::new());
    let word = |i: usize| words.get(i).map_or("", String::as_str);
    let mut at = 0;
    while at < words.len() {
        let first = match (word(at), word(at + 1)) {
            ("__attribute__" | "__attribute", "(") => at + 1,
            ("[", "[") => at,
            _ => {
                at += 1;
                continue;
            }
        };
        let mut depth = 0;
        at = first;
        loop {
            match word(at) {
                "(" | "[" | "{" => depth += 1,
                ")" | "]" | "}" => depth -= 1,
                // Deeper names are arguments, and a prefix is no attribute.
                name if depth == 2
                    && tokens[at].get_kind() == TokenKind::Identifier
                    && word(at + 1) != "::" =>
                {
                    names.push(name.trim_matches('_').to_owned());
                }
                _ => (),
            }
            inside.insert(at);
            at += 1;
            if depth == 0 || at == words.len() {
                break;
            }
        }
    }
    (names, inside)
}

/// What is known about the text of a declaration.
#[derive(Default)]
struct Text {
    /// Positions of names with a meaning.
    names: BTreeSet<u32>,
    /// Attributes and the values of default arguments.
    skipped: Vec<(u32, u32)>,
}

impl Text {
    fn skips(&self, at: u32) -> bool {
        self.skipped.iter().any(|(lo, hi)| (*lo..*hi).contains(&at))
    }
}

fn push<'a>(list: &mut Vec<Entity<'a>>, d: Entity<'a>) -> bool {
    let new = !list.contains(&d);
    if new {
        list.push(d);
    }
    new
}

struct Names<'a> {
    /// Every declaration that gave the model a word, a type or a value.
    used: Vec<Entity<'a>>,
    /// Others that had an influence, such as another overload. Their bodies
    /// have none.
    asked: Vec<Entity<'a>>,
    /// Where Clang expands a macro from a header.
    macros: BTreeSet<u32>,
    /// All declarations of the program by name.
    program: BTreeMap<String, Vec<Entity<'a>>>,
}

impl<'a> Names<'a> {
    fn ask(&mut self, d: Entity<'a>) {
        // libclang shows no parts of an implicit instance. They are those of
        // the template, or of a specialization, which has the same name.
        let implicit = class(d) && d.get_children().is_empty();
        let d = d.get_template().filter(|_| implicit).unwrap_or(d);
        if push(&mut self.asked, d) {
            self.compete(d);
        }
    }

    /// Ask about the overloads of a function and the other versions of a
    /// class template, also for each class around a member.
    fn compete(&mut self, d: Entity<'a>) {
        let own = owner(d);
        // A using-declaration can add the members of a base. libclang does
        // not show the parts of an implicit instance.
        let inherits = own.is_some_and(|p| {
            let parts = [Some(p), p.get_template()].into_iter().flatten();
            let mut parts = parts.flat_map(|p| p.get_children());
            parts.any(|c| c.get_kind() == K::BaseSpecifier)
        });
        let home = own.and_then(|p| p.get_name());
        let name = d.get_name().unwrap_or_default();
        for other in self.program.get(&name).cloned().unwrap_or_default() {
            let competes = if callable(d) {
                callable(other) && (inherits || owner(other).and_then(|p| p.get_name()) == home)
            } else {
                class(d) && class(other)
            };
            if competes {
                self.ask(other);
            }
        }
        if class(d) {
            // They choose the arguments of a class template.
            let guides = self.program.get(&format!("<deduction guide for {name}>"));
            for guide in guides.cloned().unwrap_or_default() {
                self.ask(guide);
            }
        }
        if let Some(p) = own {
            self.ask(p);
        }
    }

    /// An enumeration or a class can have operators of its own.
    fn operators(&mut self, x: Entity<'a>) {
        let own = |e: &Entity| {
            e.get_type().is_some_and(|t| {
                matches!(
                    t.get_canonical_type().get_kind(),
                    TypeKind::Enum | TypeKind::Record
                )
            })
        };
        if x.get_children().iter().any(own) {
            let all = self.program.iter();
            let all = all.filter(|(name, _)| name.starts_with("operator"));
            let all = all.flat_map(|(_, ds)| ds.clone()).collect::<Vec<_>>();
            for d in all.into_iter().filter(|d| callable(*d)) {
                self.ask(d);
            }
        }
    }

    /// Clang evaluates array bounds, template arguments and enumerators.
    /// The lowering only sees the number.
    fn constant(&mut self, e: Entity<'a>) -> Result<()> {
        let mut pending = arithmetic(e)?;
        while let Some(d) = pending.pop() {
            match d.get_kind() {
                K::NonTypeTemplateParameter => (),
                K::EnumConstantDecl => {
                    let owner = d.get_semantic_parent().context("enumeration")?;
                    push(&mut self.used, owner);
                }
                K::VarDecl => {
                    if push(&mut self.used, d) {
                        let init = expressions(d).pop().context("missing initializer")?;
                        pending.extend(arithmetic(init)?);
                    }
                }
                _ => bail!("expected a named constant"),
            }
        }
        Ok(())
    }

    /// Part of a declaration behind the model.
    fn inspect(&mut self, x: Entity<'a>) -> Result<()> {
        match x.get_kind() {
            K::TypeRef | K::TemplateRef => {
                let Some(d) = x.get_reference() else {
                    return Ok(());
                };
                let kind = d.get_kind();
                if local(d) {
                    if matches!(kind, K::TypedefDecl | K::TypeAliasDecl | K::EnumDecl) {
                        push(&mut self.used, d);
                    } else if !matches!(
                        kind,
                        K::TemplateTypeParameter | K::NonTypeTemplateParameter
                    ) {
                        self.ask(d);
                    }
                    return Ok(());
                }
                let name = d.get_name().unwrap_or_default();
                ensure!(
                    match kind {
                        K::TypedefDecl | K::TypeAliasDecl => listed(d),
                        K::ClassTemplate =>
                            TEMPLATES.contains(&name.as_str()) && standard_class(d, &name),
                        K::EnumDecl => standard_class(d, "memory_order"),
                        _ => false,
                    },
                    foreign("type", &name)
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
            K::BinaryOperator | K::CompoundAssignOperator | K::UnaryOperator => self.operators(x),
            _ => (),
        }
        Ok(())
    }

    /// A name in a declaration that had an influence. A class from a header
    /// is the same for both compilers as long as nobody asks for its size or
    /// its members.
    fn refer(&mut self, x: Entity<'a>) -> Result<()> {
        let d = x.get_reference().context("unresolved name")?;
        let name = d.get_name().unwrap_or_default();
        match d.get_kind() {
            K::TemplateTypeParameter | K::NonTypeTemplateParameter => (),
            K::OverloadedDeclRef => self.named(&name)?,
            K::EnumConstantDecl if local(d) => {
                self.ask(d.get_semantic_parent().context("enumeration")?);
            }
            _ if local(d) => {
                ensure!(
                    !callable(d) && !matches!(d.get_kind(), K::ParmDecl | K::FieldDecl),
                    "expected a named constant"
                );
                self.ask(d);
            }
            K::TypedefDecl | K::TypeAliasDecl => {
                let t = d.get_typedef_underlying_type().context("missing type")?;
                let kind = t.get_canonical_type().get_kind();
                ensure!(
                    listed(d) || matches!(kind, TypeKind::Record | TypeKind::Nullptr),
                    foreign("type", &name)
                );
            }
            K::ClassDecl | K::StructDecl | K::UnionDecl | K::ClassTemplate => (),
            K::EnumDecl if d.is_scoped() => (),
            _ => bail!(foreign("name", &name)),
        }
        Ok(())
    }

    /// Any declaration of the program could have this name.
    fn named(&mut self, name: &str) -> Result<()> {
        let all = self.program.get(name).cloned().unwrap_or_default();
        ensure!(
            !all.is_empty() && !all.iter().any(|d| callable(*d)),
            "unknown name {name}"
        );
        for d in all {
            self.ask(d);
        }
        Ok(())
    }

    fn part(&mut self, x: Entity<'a>, end: u32, text: &mut Text) -> Result<bool> {
        let (start, last) = span(x)?;
        if start >= end || text.skips(start) {
            return Ok(false);
        }
        match x.get_kind() {
            _ if x.is_attribute() => {
                text.skipped.push((start, last));
                return Ok(false);
            }
            K::TypeRef | K::TemplateRef | K::DeclRefExpr | K::OverloadedDeclRef => {
                self.refer(x)?;
                text.names.insert(position(x)?);
            }
            // Only its presence has an influence. A call that needs the
            // value contains it.
            K::ParmDecl => {
                let tokens = x.get_range().context("parameter range")?.tokenize();
                let value = tokens.iter().find(|t| t.get_spelling() == "=");
                text.skipped.extend(value.map(|t| (offset(t), last)));
                text.names.insert(position(x)?);
            }
            K::NamespaceRef
            | K::TemplateTypeParameter
            | K::NonTypeTemplateParameter
            | K::EnumConstantDecl
            | K::TypeAliasDecl => {
                text.names.insert(position(x)?);
            }
            K::BaseSpecifier => (),
            kind => {
                ensure!(x.is_expression(), "unsupported {kind:?} in a declaration");
                ensure!(calculates(x), "expected a constant arithmetic expression");
            }
        }
        Ok(true)
    }

    /// Check a declaration that had an influence, and return the range that
    /// did. libclang does not show everything, for example nothing of a
    /// noexcept(...), so each identifier has to be one it showed.
    fn head(&mut self, d: Entity<'a>) -> Result<(u32, u32)> {
        let (tokens, end) = head(d)?;
        let words = tokens.iter().map(Token::get_spelling).collect::<Vec<_>>();
        let (found, inside) = lists(&tokens, &words);
        let known = if callable(d) {
            attributes(d, PASSED, "function")?;
            PASSED
        } else {
            RECORD
        };
        if let Some(name) = found.iter().find(|n| !known.contains(&n.as_str())) {
            bail!("unsupported attribute {name} in a declaration");
        }
        let mut text = Text::default();
        text.names.insert(position(d)?);
        // In "int a = 1, b;" the text of b starts with that of a.
        if matches!(d.get_kind(), K::FieldDecl | K::VarDecl)
            && let Some(p) = d.get_semantic_parent()
        {
            let (start, name) = (span(d)?.0, position(d)?);
            let others = p.get_children().into_iter();
            let others = others.filter(|o| {
                o.get_kind() == d.get_kind() && span(*o).is_ok_and(|(at, _)| at == start)
            });
            let first = others.filter_map(|o| position(o).ok()).min();
            text.skipped.extend(first.map(|at| (at, name)));
        }
        walk(d, |x| self.part(x, end, &mut text))?;
        for (i, t) in tokens.iter().enumerate() {
            let (at, name) = (offset(t), words[i].as_str());
            if t.get_kind() != TokenKind::Identifier
                || inside.contains(&i)
                || text.names.contains(&at)
                || text.skips(at)
            {
                continue;
            }
            let listed = MACROS.iter().any(|(n, _, _)| *n == name);
            ensure!(listed || !self.macros.contains(&at), foreign("macro", name));
            if self.program.contains_key(name) && name != "std" {
                self.named(name)?;
                continue;
            }
            let known = listed
                || name == "std"
                || TEMPLATES.contains(&name)
                || TYPES.iter().any(|(n, _)| *n == name);
            if !known {
                let member = i > 0 && matches!(words[i - 1].as_str(), "::" | "." | "->");
                ensure!(!member, "unknown member {name}");
                self.named(name)?;
            }
        }
        Ok((span(d)?.0, end))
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
    let macros = root.get_children().into_iter();
    let macros = macros.filter(|d| d.get_kind() == K::MacroExpansion && d.is_in_main_file());
    let macros = macros.map(|d| Ok(span(d)?.0)).collect::<Result<_>>()?;
    let mut program = BTreeMap::new();
    declared(root, &mut program);
    let mut names = Names {
        used,
        asked: vec![],
        macros,
        program,
    };
    let mut ranges = vec![];
    let (mut next, mut asked) = (0, 0);
    loop {
        if let Some(&d) = names.used.get(next) {
            next += 1;
            ensure!(d.is_in_main_file(), "constant from a system header");
            let kind = d.get_kind();
            if matches!(kind, K::TypedefDecl | K::TypeAliasDecl | K::EnumDecl) {
                attributes(d, NAME, "type name")?;
            }
            names.inspect(d)?;
            walk(d, |x| names.inspect(x).map(|()| true))?;
            if callable(d) {
                super::choices::own_meaning(d)?;
                super::choices::confirm(d)?;
            }
            if callable(d) || kind == K::VarDecl {
                names.compete(d);
            } else {
                names.ask(d);
            }
            ranges.push(span(d)?);
        } else if let Some(&d) = names.asked.get(asked) {
            asked += 1;
            let range = names.head(d).with_context(|| {
                let name = d.get_name().unwrap_or_default();
                format!("{name} may differ for FTLC")
            })?;
            ranges.push(range);
        } else {
            break;
        }
    }
    let mut wanted = vec![];
    for d in &names.used {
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
                    name == "__builtin_bswap64" // It is in the declarations for Clang.
                        || MACROS.iter().any(|(n, _, _)| *n == name)
                        || !ranges.iter().any(|(lo, hi)| (*lo..*hi).contains(&at)),
                    foreign("macro", &name)
                );
            }
            _ if callable(d) || kind == K::VarDecl => {
                if d.get_name().is_some_and(|n| labels.contains(&n))
                    && wanted.contains(&d.get_canonical_entity())
                {
                    if kind == K::VarDecl {
                        shared(d)?;
                    } else {
                        function(d)?;
                    }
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
