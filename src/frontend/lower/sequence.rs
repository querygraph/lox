//! Abstract values for the standard sequence operations we model. Verify
//! the canonical system declarations before using any library summary.
//! Dynamic sequences expose their size and a finite prefix. Every indexed
//! read must prove both that it is live and that it lies in this prefix.
use super::*;
use clang::TemplateArgument as Arg;
use lox::evaluate;

const PREFIX: usize = 8;

pub struct StandardParam {
    pub name: String,
    pub header: &'static str,
    pub signature: String,
    pub first: usize,
    pub count: usize,
}

pub fn instance(f: Entity) -> Result<String> {
    let mut parts = vec![];
    for arg in f.get_template_arguments().unwrap_or_default() {
        parts.push(match arg {
            Arg::Type(t) => t.get_canonical_type().get_display_name(),
            Arg::Integral(s, u) => {
                if s < 0 {
                    s.to_string()
                } else {
                    u.to_string()
                }
            }
            _ => bail!("expected concrete type or integer template arguments"),
        });
    }
    let name = f.get_name().context("unnamed template")?;
    let owner = f
        .get_semantic_parent()
        .filter(|d| matches!(d.get_kind(), K::StructDecl | K::ClassDecl))
        .and_then(|d| d.get_display_name());
    let qualified = crate::cpp::name(f);
    if let Some(c) = owner {
        let prefix = qualified
            .rsplitn(3, "::")
            .nth(2)
            .map(|n| format!("{n}::"))
            .unwrap_or_default();
        let suffix = if parts.is_empty() {
            String::new()
        } else {
            format!("<{}>", parts.join(", "))
        };
        Ok(format!("{prefix}{c}::{name}{suffix}"))
    } else {
        Ok(format!("{qualified}<{}>", parts.join(", ")))
    }
}

pub fn standard_class(d: Entity<'_>, name: &str) -> bool {
    if !d.is_in_system_header() || d.get_name().as_deref() != Some(name) {
        return false;
    }
    let mut parent = d.get_semantic_parent();
    while let Some(p) = parent {
        if p.get_kind() != K::Namespace {
            return false;
        }
        if p.get_name().as_deref() == Some("std") {
            return p.get_semantic_parent() == Some(p.get_translation_unit().get_entity());
        }
        if !p.get_name().is_some_and(|n| n.starts_with("__")) {
            return false;
        }
        parent = p.get_semantic_parent();
    }
    false
}

#[derive(Clone, PartialEq)]
struct Shape {
    family: &'static str,
    extent: Option<usize>,
    bits: u8,
    signed: bool,
}

fn shape(t: Type<'_>) -> Result<Option<Shape>> {
    let Some(d) = t.get_declaration() else {
        return Ok(None);
    };
    let Some(family) = ["array", "span", "vector", "initializer_list"]
        .into_iter()
        .find(|name| standard_class(d, name))
    else {
        return Ok(None);
    };
    let args = d
        .get_template_arguments()
        .context("expected a specialized standard container")?;
    if family == "initializer_list" {
        let [Arg::Type(elem)] = args[..] else {
            bail!("unsupported initializer_list specialization")
        };
        return Ok(Some(Shape {
            family,
            extent: None,
            bits: width(elem)?,
            signed: signed(elem),
        }));
    }
    let [Arg::Type(elem), extent] = args.as_slice() else {
        bail!("unexpected sequence arguments")
    };
    let bits = width(*elem)?;
    let extent = match (family, extent) {
        ("vector", Arg::Type(allocator)) => {
            ensure!(
                bits != 1
                    && allocator
                        .get_declaration()
                        .is_some_and(|a| standard_class(a, "allocator")),
                "expected a scalar vector with the standard allocator"
            );
            None
        }
        ("span", Arg::Integral(_, u64::MAX)) => None,
        (_, Arg::Integral(_, n)) => {
            let n = usize::try_from(*n)?;
            ensure!(
                (1..=data::CAP).contains(&n),
                "expected a fixed nonempty sequence of at most {} words",
                data::CAP
            );
            Some(n)
        }
        _ => bail!("unsupported standard container specialization"),
    };
    Ok(Some(Shape {
        family,
        extent,
        bits,
        signed: signed(*elem),
    }))
}

#[derive(Clone, PartialEq)]
pub(super) struct Sequence {
    shape: Shape,
    items: Vec<Expr>,
    length: Option<Expr>,
    local: bool,
}

impl Sequence {
    pub(super) fn item(&self, i: usize) -> Option<(Expr, bool)> {
        self.items.get(i).cloned().map(|x| (x, self.shape.signed))
    }
    pub(super) fn matches(&self, t: Type) -> Result<bool> {
        Ok(shape(t)?.as_ref() == Some(&self.shape))
    }
    pub(super) fn view(&self) -> bool {
        matches!(self.shape.family, "span" | "initializer_list")
    }
    pub(super) fn size(&self) -> Expr {
        self.length
            .clone()
            .unwrap_or_else(|| Expr::lit(64, self.items.len() as u64))
    }
}

pub(super) fn parameter(
    p: Entity,
    params: &mut Vec<Input>,
) -> Result<Option<(Sequence, StandardParam)>> {
    let original = p.get_type().context("formal type")?.get_canonical_type();
    let t = data::canonical(original)?;
    let Some(s) = shape(t)? else { return Ok(None) };
    ensure!(
        s.family != "vector" || original.get_kind() == TypeKind::LValueReference,
        "vector inputs require a const reference"
    );
    let name = p
        .get_name()
        .filter(|s| !s.is_empty() && s != "result")
        .context("expected a named sequence")?;
    let first = params.len();
    let length = if s.extent.is_none() {
        params.push(Input {
            path: format!("{name}.size()"),
            bits: 64,
            signed: false,
        });
        Some(Expr::arg(64, first))
    } else {
        None
    };
    let mut items = vec![];
    for i in 0..s.extent.unwrap_or(PREFIX) {
        items.push(Expr::arg(s.bits, params.len()));
        params.push(Input {
            path: format!("{name}[{i}]"),
            bits: s.bits,
            signed: s.signed,
        });
    }
    let signature = format!("{} {name}", original.get_display_name());
    let formal = StandardParam {
        name,
        signature,
        header: s.family,
        first,
        count: params.len() - first,
    };
    Ok(Some((
        Sequence {
            shape: s,
            items,
            length,
            local: false,
        },
        formal,
    )))
}

// An overloaded subscript has the receiver before the callee. Dot calls
// place it under the member reference instead.
fn call(node: Entity<'_>) -> Result<Option<(Entity<'_>, String, Vec<Entity<'_>>)>> {
    let Some(method) = node.get_reference() else {
        return Ok(None);
    };
    if method.get_kind() != K::Method || !method.is_in_system_header() {
        return Ok(None);
    }
    let name = method.get_name().context("unnamed method")?;
    let owner = method.get_semantic_parent().context("missing owner")?;
    if !["array", "span", "vector", "initializer_list"]
        .into_iter()
        .any(|k| standard_class(owner, k))
    {
        return Ok(None);
    }
    let children = node.get_children();
    let (base, values) = match children.as_slice() {
        [base, _, index] if name == "operator[]" => (*base, vec![*index]),
        [callee, args @ ..] if callee.get_kind() == K::MemberRefExpr => {
            let [base] = callee.get_children()[..] else {
                bail!("expected a direct method receiver")
            };
            (base, args.to_vec())
        }
        _ => bail!("unsupported sequence operation"),
    };
    let t = base
        .get_type()
        .context("missing sequence type")?
        .get_canonical_type();
    ensure!(
        t.get_declaration()
            .is_some_and(|x| x.get_canonical_entity() == owner.get_canonical_entity()),
        "sequence owner mismatch"
    );
    Ok(Some((base, name, values)))
}

impl<'a> Lower<'a, '_> {
    fn sequence_index(
        &self,
        name: &str,
        values: &[Entity<'a>],
        len: Expr,
        args: &Bindings<'a>,
    ) -> Result<Expr> {
        let mut index = match (name, values) {
            ("operator[]" | "at", [i]) => self.expression(*i, args)?,
            ("front", []) => Expr::lit(64, 0),
            ("back", []) => binary("-", 64, len, Expr::lit(64, 1)).map_err(anyhow::Error::msg)?,
            _ => bail!("expected a sequence element"),
        };
        ensure!(index.bits == 64, "expected a 64-bit size_type");
        if let Some(k) = evaluate::run(&index, &[]) {
            index = Expr::lit(64, k);
        }
        Ok(index)
    }

    pub(super) fn sequence_target<'b>(
        &self,
        node: Entity<'a>,
        args: &'b mut Bindings<'a>,
    ) -> Result<Option<(&'b mut [Expr], Expr)>> {
        let Some((base, name, values)) = call(node)? else {
            return Ok(None);
        };
        let slot = args.slot(base)?;
        let (decl, Data::Sequence(s)) = &args[slot] else {
            bail!("expected a local sequence")
        };
        ensure!(
            decl.get_kind() == K::VarDecl && s.local && !s.view() && s.length.is_none(),
            "only local array and vector element writes"
        );
        let index = self.sequence_index(&name, &values, s.size(), args)?;
        let Data::Sequence(s) = &mut args[slot].1 else {
            unreachable!()
        };
        Ok(Some((&mut s.items, index)))
    }

    pub(super) fn standard_read(
        &self,
        node: Entity<'a>,
        args: &Bindings<'a>,
        n: u8,
    ) -> Result<Option<Expr>> {
        let Some((base, name, values)) = call(node)? else {
            return Ok(None);
        };
        let Data::Sequence(s) = data::lookup(base, args)? else {
            bail!("expected sequence")
        };
        let len = s.size();
        let value = match (name.as_str(), values.as_slice()) {
            ("size", []) => len,
            ("empty", []) => binary("==", 1, len, Expr::lit(64, 0)).map_err(anyhow::Error::msg)?,
            ("operator[]" | "at" | "front" | "back", _) => {
                let index = self.sequence_index(&name, &values, len.clone(), args)?;
                let ok = binary("<", 1, index.clone(), len).map_err(anyhow::Error::msg)?;
                if s.length.is_some() {
                    self.require(ok, "subscript must be below the live element count");
                    let modeled = binary("<", 1, index.clone(), Expr::lit(64, PREFIX as u64))
                        .map_err(anyhow::Error::msg)?;
                    self.require(modeled, "dynamic sequence read exceeds the observed prefix");
                }
                if s.items.is_empty() {
                    self.require(Expr::lit(1, 0), "cannot read an empty sequence");
                    Expr::lit(s.shape.bits, 0)
                } else {
                    self.element(&s.items, index)?
                }
            }
            _ => bail!("unsupported standard sequence read {name}"),
        };
        ensure!(value.bits == n, "unsupported standard element conversion");
        Ok(Some(value))
    }

    pub(super) fn list_argument(
        &self,
        node: Entity<'a>,
        args: &Bindings<'a>,
    ) -> Result<Option<Sequence>> {
        let t = node
            .get_type()
            .context("initializer list type")?
            .get_canonical_type();
        if !t
            .get_declaration()
            .is_some_and(|d| standard_class(d, "initializer_list"))
        {
            return Ok(None);
        }
        if data::peel(node)?.get_kind() == K::DeclRefExpr {
            return Ok(None);
        }
        self.standard_local(t, node, args)
    }

    pub(super) fn standard_local(
        &self,
        t: Type<'a>,
        init: Entity<'a>,
        args: &Bindings<'a>,
    ) -> Result<Option<Sequence>> {
        let Some(s) = shape(t)? else { return Ok(None) };
        let mut items = vec![];
        match s.family {
            "initializer_list" => {
                let values = data::peel(init)?;
                if values.get_kind() == K::InitListExpr {
                    for item in values.get_children() {
                        ensure!(
                            item.is_expression() && items.len() < data::CAP,
                            "expected a bounded initializer list"
                        );
                        items.push(cast(
                            s.bits,
                            item.get_type().is_some_and(signed),
                            self.expression(item, args)?,
                        ));
                    }
                } else {
                    ensure!(
                        values.get_kind() == K::CallExpr
                            && values.get_reference().is_some_and(
                                |c| c.is_default_constructor() && c.is_in_system_header()
                            )
                            && values.get_arguments().is_some_and(|xs| xs.is_empty()),
                        "expected a braced initializer list"
                    );
                }
            }
            "vector" => {
                ensure!(
                    init.get_kind() == K::CallExpr
                        && init
                            .get_reference()
                            .is_some_and(|c| c.is_default_constructor() && c.is_in_system_header())
                        && init.get_arguments().is_some_and(|a| a.is_empty()),
                    "expected an empty vector with the standard allocator"
                );
                self.inputs
                    .assumptions
                    .borrow_mut()
                    .insert("standard allocations succeed and the call returns normally".into());
            }
            "array" => {
                ensure!(
                    init.get_kind() == K::InitListExpr,
                    "expected array initializer"
                );
                let mut xs = init.get_children();
                if let [x] = xs[..]
                    && x.get_kind() == K::InitListExpr
                {
                    xs = x.get_children();
                }
                let count = s.extent.context("array extent")?;
                ensure!(xs.len() <= count, "excess initializers");
                for e in xs {
                    items.push(cast(
                        s.bits,
                        e.get_type().is_some_and(signed),
                        self.expression(e, args)?,
                    ));
                }
                items.resize(count, Expr::lit(s.bits, 0));
            }
            "span" => {
                let actual = init.get_arguments().context("span constructor")?;
                let [array] = actual[..] else {
                    bail!("span needs one backing array")
                };
                let original = data::peel(array)?
                    .get_type()
                    .context("array type")?
                    .get_canonical_type();
                ensure!(
                    original.is_const_qualified()
                        || original
                            .get_element_type()
                            .is_some_and(|t| t.is_const_qualified()),
                    "local span needs immutable backing storage"
                );
                items = match data::lookup(array, args)? {
                    Data::Array(xs) => xs.clone(),
                    Data::Sequence(a) if a.shape.family == "array" => a.items.clone(),
                    _ => bail!("span must refer to an initialized fixed array"),
                };
                ensure!(
                    s.extent.is_none_or(|n| n == items.len()) && items[0].bits == s.bits,
                    "incompatible span extent"
                );
            }
            _ => unreachable!(),
        }
        Ok(Some(Sequence {
            shape: s,
            items,
            length: None,
            local: true,
        }))
    }

    pub(super) fn standard_update(
        &self,
        node: Entity<'a>,
        args: &mut Bindings<'a>,
    ) -> Result<usize> {
        let (base, name, values) = call(node)?.context("unsupported call statement")?;
        let arg = match (name.as_str(), values.as_slice()) {
            ("push_back", [v]) => Some(self.expression(*v, args)?),
            ("pop_back" | "clear", []) => None,
            _ => bail!("unsupported sequence mutation"),
        };
        let slot = args.slot(base)?;
        let (decl, Data::Sequence(s)) = &mut args[slot] else {
            bail!("not a local vector")
        };
        ensure!(
            decl.get_kind() == K::VarDecl && s.local && s.shape.family == "vector",
            "only local vector mutation"
        );
        if let Some(x) = arg {
            ensure!(
                x.bits == s.shape.bits && s.items.len() < data::CAP,
                "unsupported push or vector too large"
            );
            s.items.push(x);
        } else if name == "clear" {
            s.items.clear();
        } else if s.items.pop().is_none() {
            self.require(Expr::lit(1, 0), "cannot pop an empty vector");
        }
        Ok(slot)
    }
}
