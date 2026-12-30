//! Which function a call means depends on every candidate, also on those in
//! the headers of FTLC, which Clang never sees. So let FTLC say what it chose.
//! A [[deprecated]] mark has no influence on a choice, and the warning about
//! it names the chosen function. A call without its warning is refused.
use super::*;
use crate::{
    frontend::{FLAGS, output_of},
    outline::local,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
    process::Command,
    rc::Rc,
};

/// One warning: the marked function, and the template instance around the
/// call if there is one.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Report {
    pub id: u32,
    pub instance: Option<String>,
}

type Reports = BTreeMap<(usize, usize), BTreeSet<Report>>;

/// Read the warnings about marks by line and column. Any sign that some are
/// missing is an error.
pub(crate) fn read(log: &str) -> Result<Reports> {
    ensure!(!log.contains("not shown"), "FTLC left out some warnings");
    let mut found = Reports::new();
    let mut last: Option<((usize, usize), Report)> = None;
    for line in log.lines() {
        if let Some((_, rest)) = line.split_once("note: in instantiation of '") {
            // The innermost instance comes first.
            if let Some((_, report)) = &mut last
                && report.instance.is_none()
            {
                report.instance = Some(rest.to_owned());
            }
        } else if let Some((place, message)) = line.split_once(": warning: ") {
            if let Some((at, report)) = last.take() {
                found.entry(at).or_default().insert(report);
            }
            let Some((_, id)) = message.split_once("is deprecated: lox ") else {
                continue;
            };
            let id = id.split_whitespace().next().context("mark")?.parse()?;
            let mut parts = place.rsplit(':');
            let column = parts.next().context("column")?.parse()?;
            let line = parts.next().context("line")?.parse()?;
            last = Some(((line, column), Report { id, instance: None }));
        }
    }
    if let Some((at, report)) = last {
        found.entry(at).or_default().insert(report);
    }
    Ok(found)
}

/// Does FTLC's name of an instance fit? It prints 'f<T>' with T = int for a
/// function, 'C<int,4>::f' for a member, and both for a member template.
pub(crate) fn names_instance(shown: &str, class: Option<&str>, args: &str) -> bool {
    let plain = |s: &str| s.replace(' ', "");
    let (name, with) = shown
        .split_once("' with ")
        .unwrap_or((shown.trim_end_matches('\''), ""));
    let name = plain(name);
    let member = class.is_none_or(|class| {
        let class = plain(class);
        name.rsplit_once("::").is_some_and(|(owner, _)| {
            owner
                .strip_suffix(&class)
                .is_some_and(|rest| rest.is_empty() || rest.ends_with("::"))
        })
    });
    member && plain(with) == plain(args)
}

struct Source {
    ftlc: PathBuf,
    text: String,
    answer: Option<Rc<Answer>>,
}

struct Answer {
    /// The mark at each declared name.
    marks: BTreeMap<u32, u32>,
    /// Where the marks were put, and their lengths.
    shifts: Vec<(usize, usize)>,
    text: String,
    reports: Reports,
}

thread_local! {
    static SOURCE: RefCell<Option<Source>> = const { RefCell::new(None) };
}

/// Calls in this text can be confirmed while `inspect` runs.
pub(crate) fn with<T>(ftlc: &Path, text: &str, inspect: impl FnOnce() -> T) -> T {
    struct Restore(Option<Source>);
    impl Drop for Restore {
        fn drop(&mut self) {
            SOURCE.set(self.0.take());
        }
    }
    let _restore = Restore(SOURCE.replace(Some(Source {
        ftlc: ftlc.to_owned(),
        text: text.to_owned(),
        answer: None,
    })));
    inspect()
}

fn place(e: Entity) -> Result<u32> {
    let at = e.get_location().context("missing source location")?;
    Ok(at.get_file_location().offset)
}

/// Where a mark can stand: after the declared name and its template
/// arguments, before the parameters.
fn slot(d: Entity) -> Option<usize> {
    let name = place(d).ok()?;
    let tokens = d.get_range()?.tokenize();
    let at = |i: usize| {
        tokens
            .get(i)
            .map(|t| t.get_location().get_file_location().offset)
    };
    let word = |i: usize| tokens.get(i).map(|t| t.get_spelling());
    let mut i = (0..tokens.len()).find(|i| at(*i) == Some(name))?;
    if word(i)? == "operator" && word(i + 1)? == "(" {
        i += 2;
    }
    while word(i + 1)? != "(" {
        i += 1;
    }
    Some(at(i + 1)? as usize)
}

fn declarations<'a>(scope: Entity<'a>, found: &mut Vec<Entity<'a>>) {
    for d in scope.get_children().into_iter().filter(|d| local(*d)) {
        match d.get_kind() {
            K::FunctionDecl
            | K::FunctionTemplate
            | K::Method
            | K::Constructor
            | K::ConversionFunction => found.push(d),
            // A friend that is only declared cannot have an attribute.
            K::FriendDecl => found.extend(
                d.get_children()
                    .into_iter()
                    .filter(|f| f.is_definition() && f.get_kind() != K::ClassTemplate),
            ),
            K::Namespace
            | K::LinkageSpec
            | K::UnexposedDecl
            | K::ClassDecl
            | K::StructDecl
            | K::UnionDecl
            | K::ClassTemplate
            | K::ClassTemplatePartialSpecialization => declarations(d, found),
            _ => (),
        }
    }
}

/// Classes whose methods FTLC checks only when something uses them.
fn classes<'a>(scope: Entity<'a>, found: &mut Vec<Entity<'a>>) {
    for d in scope.get_children().into_iter().filter(|d| local(*d)) {
        match d.get_kind() {
            K::Namespace | K::LinkageSpec | K::UnexposedDecl => classes(d, found),
            K::ClassDecl | K::StructDecl | K::UnionDecl
                if d.is_definition() && d.get_name().is_some() && !d.is_anonymous() =>
            {
                found.push(d);
                classes(d, found);
            }
            _ => (),
        }
    }
}

/// Is there no way to write this type?
fn unnamed(ty: &str) -> bool {
    ty.contains("(anonymous") || ty.contains("(unnamed")
}

/// Expressions that use the methods defined inside a class.
fn addresses(class: Entity, path: &str) -> Vec<String> {
    let all = class.get_children();
    let mut uses = vec![];
    for m in &all {
        let kind = matches!(m.get_kind(), K::Method | K::ConversionFunction);
        let body = m
            .get_children()
            .iter()
            .any(|c| c.get_kind() == K::CompoundStmt);
        let immediate = m
            .get_range()
            .is_none_or(|r| r.tokenize().iter().any(|t| t.get_spelling() == "consteval"));
        let (Some(name), Some(ty)) = (m.get_name(), m.get_type()) else {
            continue;
        };
        if !kind || !body || immediate {
            continue;
        }
        if m.is_static_method() {
            // Its address alone is no use for FTLC.
            let types = m.get_arguments().unwrap_or_default().into_iter();
            let types = types.filter_map(|p| p.get_type());
            let types = types.map(|t| t.get_canonical_type().get_display_name());
            let types = types.collect::<Vec<_>>();
            if !types.iter().any(|t| unnamed(t)) {
                let values = types.iter().map(|t| format!("::lox_value<{t}>()"));
                let values = values.collect::<Vec<_>>().join(", ");
                uses.push(format!("(void){path}::{name}({values});"));
            }
            continue;
        }
        let same = all.iter().filter(|o| o.get_name().as_ref() == Some(&name));
        if same.count() == 1 {
            uses.push(format!("(void)&{path}::{name};"));
            continue;
        }
        let ty = ty.get_canonical_type().get_display_name();
        if unnamed(&ty) {
            continue;
        }
        let pointer = format!("::lox_member<{path}, {ty}>");
        uses.push(format!("(void)static_cast<{pointer}>(&{path}::{name});"));
    }
    uses
}

/// FTLC checks the body of a method inside a class only if something uses
/// it. Friends that use them all have no influence on any choice. If one of
/// them fails to do so, the calls in that method stay unconfirmed.
fn uses(root: Entity, text: &str, slots: &mut BTreeMap<usize, String>) -> Option<String> {
    let mut found = vec![];
    classes(root, &mut found);
    let mut end = String::from(
        "\ntemplate <class C, class F> using lox_member = F C::*;\ntemplate <class T> T lox_value();\n",
    );
    for class in found {
        let (mut path, mut around, mut spaces) = (vec![], vec![], vec![]);
        let mut scope = Some(class);
        while let Some(s) = scope {
            match s.get_kind() {
                K::Namespace => spaces.push(s.get_name().unwrap_or_default()),
                K::ClassDecl | K::StructDecl | K::UnionDecl => {
                    path.push(s.get_display_name()?);
                    around.push(s.get_range()?.get_end().get_file_location().offset as usize);
                }
                _ => (),
            }
            scope = s.get_semantic_parent();
        }
        path.reverse();
        let all = addresses(class, &path.join("::"));
        if all.is_empty() {
            continue;
        }
        let name = format!("lox_use_{}", place(class).ok()?);
        for after in around {
            let at = after.checked_sub(1)?;
            if text.get(at..after) != Some("}") {
                return None;
            }
            *slots.entry(at).or_default() += &format!(" friend void {name}(); ");
        }
        for space in spaces.iter().rev() {
            end += &format!("namespace {space} {{ ");
        }
        end += &format!("void {name}() {{ {} }}", all.join(" "));
        end += &" }".repeat(spaces.len());
        end.push('\n');
    }
    Some(end)
}

fn ask(source: &Source, root: Entity) -> Result<Answer> {
    let mut found = vec![];
    declarations(root, &mut found);
    let mut marks = BTreeMap::new();
    let mut slots = BTreeMap::new();
    for d in found {
        let id = place(d.get_canonical_entity())?;
        marks.insert(place(d)?, id);
        if let Some(at) = slot(d) {
            slots.insert(at, format!(" [[deprecated(\"lox {id}\")]] "));
        }
    }
    let mut more = slots.clone();
    let used = uses(root, &source.text, &mut more)
        .context("no uses")
        .and_then(|end| reports(source, &more, &end).map(|r| (r, more)));
    // Without these uses there are fewer reports, so fewer models.
    let (reports, slots) = match used {
        Ok(answer) => answer,
        Err(_) => (reports(source, &slots, "")?, slots),
    };
    Ok(Answer {
        marks,
        shifts: slots.into_iter().map(|(at, s)| (at, s.len())).collect(),
        text: source.text.clone(),
        reports,
    })
}

/// Run FTLC on the text with these insertions.
fn reports(source: &Source, slots: &BTreeMap<usize, String>, end: &str) -> Result<Reports> {
    let mut text = String::new();
    let mut done = 0;
    for (&at, new) in slots {
        text += source.text.get(done..at).context("mark outside the text")?;
        text += new;
        done = at;
    }
    text += &source.text[done..];
    text += end;
    // Count the lines of this text, not those of the original files.
    let text = text
        .split('\n')
        .map(|line| {
            let marker = line
                .strip_prefix("# ")
                .is_some_and(|s| s.starts_with(|c: char| c.is_ascii_digit()));
            if marker { "" } else { line }
        })
        .collect::<Vec<_>>();
    let text = text.join("\n");
    let mut file = tempfile::NamedTempFile::new()?;
    std::io::Write::write_all(&mut file, text.as_bytes())?;
    let run = output_of(
        Command::new(&source.ftlc)
            .args(FLAGS)
            .args(["--all-warnings", "-Wdeprecated-declarations"])
            .args(["-fsyntax-only", "-x", "c++", "-"])
            .stdin(file.reopen()?),
    )
    .context("FTLC does not name the functions it chose")?;
    read(&String::from_utf8(run.stderr)?)
}

impl Answer {
    /// Line and column in the marked text.
    fn position(&self, offset: u32) -> Result<(usize, usize)> {
        let offset = offset as usize;
        let before = self
            .text
            .get(..offset)
            .context("position outside the text")?;
        let start = before.rfind('\n').map_or(0, |i| i + 1);
        let moved = self
            .shifts
            .iter()
            .filter(|(at, _)| (start..=offset).contains(at));
        let moved = moved.map(|(_, n)| n).sum::<usize>();
        let line = before.matches('\n').count() + 1;
        Ok((line, offset - start + moved + 1))
    }
}

/// The position of a called name. For a member, the call itself starts at
/// the object.
fn called(x: Entity) -> Result<u32> {
    let mut callee = x.get_children().into_iter().next();
    while let Some(e) = callee.filter(|e| e.get_kind() == K::UnexposedExpr) {
        callee = e.get_children().into_iter().next();
    }
    match callee {
        Some(e) if e.get_kind() == K::MemberRefExpr && e.get_location().is_some() => place(e),
        _ if x.get_location().is_some() => place(x),
        // An implicit conversion has only the range of its operand.
        _ => {
            let range = x.get_range().context("missing source location")?;
            Ok(range.get_start().get_file_location().offset)
        }
    }
}

/// Check every call in the body of a function behind the model.
pub(super) fn confirm(d: Entity) -> Result<()> {
    let mut calls = BTreeMap::<u32, BTreeSet<Option<u32>>>::new();
    let mut targets = vec![];
    d.visit_children(|x, _| {
        if x.get_kind() == K::CallExpr {
            targets.push(x);
        }
        clang::EntityVisitResult::Recurse
    });
    if targets.is_empty() {
        return Ok(());
    }
    let answer = SOURCE.with_borrow_mut(|source| {
        let source = source.as_mut().context("no source to confirm")?;
        if source.answer.is_none() {
            let root = d.get_translation_unit().get_entity();
            source.answer = Some(Rc::new(ask(source, root)?));
        }
        source.answer.clone().context("no answer")
    })?;
    let mut names = BTreeMap::new();
    for x in targets {
        let f = x.get_reference();
        let id = f
            .filter(|f| local(*f))
            .map(place)
            .transpose()?
            .and_then(|at| answer.marks.get(&at).copied());
        let at = called(x)?;
        calls.entry(at).or_default().insert(id);
        names.insert(at, f.and_then(|f| f.get_name()).unwrap_or_default());
    }
    let template = d.get_template().is_some();
    let class = d
        .get_semantic_parent()
        .filter(|p| p.get_template().is_some())
        .and_then(|p| p.get_display_name());
    let mut args = vec![];
    if let Some(t) = d
        .get_template()
        .filter(|t| t.get_kind() == K::FunctionTemplate)
    {
        let params = t.get_children().into_iter();
        let params = params.filter(|p| {
            matches!(
                p.get_kind(),
                K::TemplateTypeParameter | K::NonTypeTemplateParameter
            )
        });
        for (p, a) in params.zip(d.get_template_arguments().unwrap_or_default()) {
            let value = match a {
                clang::TemplateArgument::Type(t) => t.get_canonical_type().get_display_name(),
                clang::TemplateArgument::Integral(n, _) => n.to_string(),
                _ => bail!("unsupported template argument"),
            };
            args.push(format!("{} = {value}", p.get_name().unwrap_or_default()));
        }
    }
    let args = args.join(", ");
    let empty = BTreeSet::new();
    let here = |r: &&Report| match &r.instance {
        Some(shown) => template && names_instance(shown, class.as_deref(), &args),
        None => !template,
    };
    // FTLC may call something where Clang sees no call.
    let range = d.get_range().context("missing source range")?;
    let [from, to] = [range.get_start(), range.get_end()]
        .map(|at| answer.position(at.get_file_location().offset));
    let mut known = BTreeSet::new();
    for at in calls.keys() {
        known.insert(answer.position(*at)?);
    }
    for (at, all) in answer.reports.range(from?..to?) {
        ensure!(
            known.contains(at) || !all.iter().any(|r| here(&r)),
            "FTLC calls a function at {}:{} that Clang does not",
            at.0,
            at.1
        );
    }
    for (at, wanted) in calls {
        let wanted = wanted.into_iter().flatten().collect::<BTreeSet<_>>();
        let all = answer.reports.get(&answer.position(at)?).unwrap_or(&empty);
        let chosen = all
            .iter()
            .filter(here)
            .map(|r| r.id)
            .collect::<BTreeSet<_>>();
        ensure!(
            chosen == wanted,
            "FTLC does not confirm which {} this calls",
            names[&at]
        );
    }
    Ok(())
}

/// FTLC gives a function with C linkage and the name of a library function
/// the meaning of the library, whatever its body says. It knows these names
/// without a header.
pub(super) fn own_meaning(f: Entity) -> Result<()> {
    let linked = |d: Entity| {
        d.get_lexical_parent()
            .is_some_and(|p| p.get_kind() == K::LinkageSpec)
    };
    if !linked(f) && !linked(f.get_canonical_entity()) {
        return Ok(());
    }
    let name = f.get_name().context("function name")?;
    let ftlc = SOURCE.with_borrow(|s| s.as_ref().map(|s| s.ftlc.clone()));
    let ask = |text: String| -> Result<std::process::Output> {
        let mut file = tempfile::NamedTempFile::new()?;
        std::io::Write::write_all(&mut file, text.as_bytes())?;
        Ok(Command::new(ftlc.as_ref().context("no source to confirm")?)
            .args(FLAGS)
            .args(["-fsyntax-only", "-x", "c++", "-"])
            .stdin(file.reopen()?)
            .output()?)
    };
    // Declared first, the name is found. So a failure below is about it.
    ensure!(
        ask(format!("void {name}();\nauto lox = &{name};\n"))?
            .status
            .success(),
        "cannot ask FTLC about {name}"
    );
    let run = ask(format!("auto lox = &{name};\n"))?;
    let log = String::from_utf8_lossy(&run.stderr);
    ensure!(
        !run.status.success() && log.contains(&format!("undeclared identifier '{name}'")),
        "{name} is a library function for FTLC"
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn warnings_give_the_function_and_the_innermost_instance() {
        let log = "\
<stdin>:4:7: warning: 'g' is deprecated: lox 12 [-Wdeprecated-declarations]
    4 | g(x)
note: in instantiation of 'C<int,4>::f'
note: in instantiation of 'outer<T>' with T = int
<stdin>:4:7: warning: 'g' is deprecated: lox 30 [-Wdeprecated-declarations]
<stdin>:5:1: warning: 'old' is deprecated: use new [-Wdeprecated-declarations]
note: in instantiation of 'other'
";
        let found = read(log).unwrap();
        let report = |id, instance: Option<&str>| Report {
            id,
            instance: instance.map(str::to_owned),
        };
        let wanted = [report(12, Some("C<int,4>::f'")), report(30, None)];
        assert_eq!(found, BTreeMap::from([((4, 7), BTreeSet::from(wanted))]));
    }

    #[test]
    fn incomplete_warnings_are_an_error() {
        assert!(read("12 warnings of this kind not shown").is_err());
        assert!(read("a:4:x: warning: 'g' is deprecated: lox 12 [-W]").is_err());
        assert!(read("a:4:7: warning: 'g' is deprecated: lox twelve [-W]").is_err());
    }

    #[test]
    fn instances_match_by_class_and_arguments() {
        assert!(names_instance(
            "f<T>' with T = unsigned long",
            None,
            "T = unsigned long"
        ));
        assert!(!names_instance(
            "f<T>' with T = unsigned long",
            None,
            "T = unsigned long long"
        ));
        assert!(names_instance("n::C<int,4>::f'", Some("C<int, 4>"), ""));
        assert!(!names_instance("n::C<int,4>::f'", Some("C<int, 5>"), ""));
        assert!(!names_instance("n::BC<int,4>::f'", Some("C<int, 4>"), ""));
        assert!(!names_instance("many<#4>'", None, "N = 4"));
    }
}
