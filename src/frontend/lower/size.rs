//! `sizeof` for integers and arrays of them. Before each run both compilers
//! confirm the sizes used here. The size of any other type can differ in FTLC.
use super::*;

/// The size in bytes of an integer or an array of integers.
fn bytes(t: Type) -> Result<u64> {
    let t = t.get_canonical_type();
    if t.get_kind() == TypeKind::ConstantArray {
        let count = t.get_size().context("array size")? as u64;
        let each = bytes(t.get_element_type().context("array element")?)?;
        return each.checked_mul(count).context("array size");
    }
    Ok(u64::from(width(t)?).div_ceil(8))
}

/// The arguments of the templates around this function. libclang shows the
/// name of a parameter, and not its type here.
fn arguments<'a>(f: Entity<'a>) -> Result<Vec<Type<'a>>> {
    let mut found = vec![];
    let mut scope = Some(f);
    while let Some(s) = scope {
        for a in s.get_template_arguments().unwrap_or_default() {
            match a {
                clang::TemplateArgument::Type(t) => found.push(t),
                clang::TemplateArgument::Integral(..) => (),
                _ => bail!("unsupported template argument around sizeof"),
            }
        }
        if let Some(t) = s.get_type() {
            let types = t.get_template_argument_types().unwrap_or_default();
            found.extend(types.into_iter().flatten());
        }
        scope = s.get_semantic_parent();
    }
    Ok(found)
}

impl<'a> Lower<'a, '_> {
    /// Is this the name of a type parameter around the current function?
    fn parameter(&self, name: &str) -> bool {
        let mut scope = self.stack.last().copied();
        while let Some(s) = scope {
            let parts = s.get_template().map(|t| t.get_children());
            if parts.unwrap_or_default().iter().any(|p| {
                p.get_kind() == K::TemplateTypeParameter && p.get_name().as_deref() == Some(name)
            }) {
                return true;
            }
            scope = s.get_semantic_parent();
        }
        false
    }

    pub(super) fn size(&self, node: Entity<'a>, n: u8) -> Result<Expr> {
        let tokens = node.get_range().context("sizeof range")?.tokenize();
        let text = tokens.iter().map(|t| t.get_spelling()).collect::<Vec<_>>();
        ensure!(
            text.first().is_some_and(|t| t == "sizeof") && text.get(1).is_none_or(|t| t != "..."),
            "unsupported operator {}",
            text.first().map_or("", String::as_str)
        );
        let known = match node.evaluate() {
            Some(Value::UnsignedInteger(k)) => k,
            Some(Value::SignedInteger(k)) => k as u64,
            _ => bail!("sizeof was not evaluated"),
        };
        let wanted = match node.get_children()[..] {
            [x] if x.is_expression() => vec![bytes(x.get_type().context("sizeof operand")?)?],
            // The type is in the text only: one name, or built-in words.
            [r] if r.get_kind() == K::TypeRef && text.len() == 4 => {
                let d = r.get_reference().context("sizeof type")?;
                vec![bytes(d.get_type().context("sizeof type")?)?]
            }
            // An instance does not refer to the parameter it replaced.
            [] if text.len() == 4 && self.parameter(&text[2]) => {
                let f = self.stack.last().context("sizeof outside of a function")?;
                let all = arguments(*f)?;
                all.into_iter().map(bytes).collect::<Result<Vec<_>>>()?
            }
            [] => {
                let words = text.get(2..text.len() - 1).unwrap_or_default();
                let has = |w: &str| words.iter().any(|t| t == w);
                let plain = |t: &String| {
                    matches!(
                        t.as_str(),
                        "bool"
                            | "char"
                            | "short"
                            | "int"
                            | "long"
                            | "signed"
                            | "unsigned"
                            | "const"
                    )
                };
                ensure!(
                    !words.is_empty() && words.iter().all(plain),
                    "unsupported type in sizeof"
                );
                vec![match () {
                    () if has("bool") || has("char") => 1,
                    () if has("short") => 2,
                    () if has("long") => 8,
                    () => 4,
                }]
            }
            _ => bail!("unsupported type in sizeof"),
        };
        ensure!(
            wanted.contains(&known),
            "sizeof failed its independent check"
        );
        Ok(Expr::lit(n, known))
    }
}
