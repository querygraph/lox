//! Entry objects are initialized and live for the call. Records and
//! fixed-size arrays are projections, with stable identities. No reads
//! through raw pointers or implicit disjointness assumptions.
use super::*;
use lox::{evaluate, ir::Term};

pub(super) const CAP: usize = 64;

#[derive(Clone)]
pub(super) enum Record {
    Entry(String, state::Fields),
    Local(Vec<(String, Expr)>),
}

#[derive(Clone)]
pub(super) enum Data {
    Scalar(Expr),
    Raw(Address),
    Unique(Address),
    Reference(Address),
    Object(Record),
    Array(Vec<Expr>),
    Sequence(sequence::Sequence),
}

pub(super) fn canonical(t: Type<'_>) -> Result<Type<'_>> {
    let mut t = t.get_canonical_type();
    if t.get_kind() == TypeKind::LValueReference {
        t = t
            .get_pointee_type()
            .context("reference without referent")?
            .get_canonical_type();
        ensure!(
            t.is_const_qualified()
                || (t.get_kind() == TypeKind::ConstantArray
                    && t.get_element_type().is_some_and(|e| e.is_const_qualified())),
            "only const reference parameters"
        );
    }
    ensure!(!t.is_volatile_qualified(), "volatile access");
    Ok(t)
}

fn array_type(t: Type) -> Result<(usize, u8)> {
    let n = t.get_size().context("unknown array extent")?;
    ensure!(
        (1..=CAP).contains(&n),
        "expected an array of 1 to {CAP} words"
    );
    let w = width(t.get_element_type().context("missing array element type")?)?;
    Ok((n, w))
}

pub(super) fn parameter(p: Entity, params: &mut Vec<Input>) -> Result<Data> {
    let original = p
        .get_type()
        .context("missing formal type")?
        .get_canonical_type();
    let t = canonical(original)?;
    let path = p.get_name().unwrap_or_default();
    match t.get_kind() {
        TypeKind::Record => {
            ensure!(
                !path.is_empty()
                    && (original.get_kind() == TypeKind::LValueReference || t.is_pod()),
                "record must be a named const reference or trivial value"
            );
            let def = t.get_declaration().context("incomplete record")?;
            ensure!(
                matches!(def.get_kind(), K::ClassDecl | K::StructDecl),
                "expected class or struct"
            );
            Ok(Data::Object(Record::Entry(
                format!("{path}."),
                state::Fields::new(),
            )))
        }
        TypeKind::ConstantArray => {
            ensure!(
                !path.is_empty() && original.get_kind() == TypeKind::LValueReference,
                "a decayed array has no bound"
            );
            let (n, bits) = array_type(t)?;
            let mut xs = Vec::new();
            for i in 0..n {
                xs.push(Expr::arg(bits, params.len()));
                params.push(Input {
                    path: format!("{path}[{i}]"),
                    bits,
                    signed: t.get_element_type().is_some_and(signed),
                });
            }
            Ok(Data::Array(xs))
        }
        _ => {
            let bits = width(t)?;
            let x = Expr::arg(bits, params.len());
            params.push(Input {
                path,
                bits,
                signed: signed(t),
            });
            Ok(Data::Scalar(x))
        }
    }
}

pub(super) fn peel(mut e: Entity<'_>) -> Result<Entity<'_>> {
    while matches!(e.get_kind(), K::UnexposedExpr | K::ParenExpr) {
        let [child] = e.get_children()[..] else {
            bail!("unrecognized wrapper")
        };
        ensure!(
            e.get_kind() != K::UnexposedExpr || e.get_range() == child.get_range(),
            "unrecognized conversion"
        );
        e = child;
    }
    Ok(e)
}

pub(super) fn lookup<'a, 'b>(node: Entity<'a>, args: &'b [(Entity<'a>, Data)]) -> Result<&'b Data> {
    let base = peel(node)?;
    ensure!(
        base.get_kind() == K::DeclRefExpr,
        "expected a named local object"
    );
    let r = base.get_reference().context("unresolved object")?;
    args.iter()
        .rev()
        .find(|(a, _)| *a == r)
        .map(|(_, v)| v)
        .context("object lies outside this frame")
}

impl Data {
    pub(super) fn matches(&self, t: Type) -> Result<()> {
        let t = canonical(t)?;
        let ok = match self {
            Self::Scalar(x) => x.bits == width(t)?,
            Self::Raw(_) | Self::Unique(_) | Self::Reference(_) => false,
            Self::Array(xs) => {
                t.get_kind() == TypeKind::ConstantArray && array_type(t)? == (xs.len(), xs[0].bits)
            }
            Self::Object(_) => t.get_kind() == TypeKind::Record,
            Self::Sequence(seq) => seq.matches(t)?,
        };
        ensure!(ok, "argument type mismatch");
        Ok(())
    }
}

pub(super) fn field_name(field: Entity) -> Result<String> {
    admit::field(field)?;
    field
        .get_name()
        .filter(|v| !v.is_empty())
        .context("anonymous member")
}

impl<'a> Lower<'a, '_> {
    pub(super) fn receiver(
        &self,
        member: Entity<'a>,
        bases: &[Entity<'a>],
        args: &Bindings<'a>,
    ) -> Result<Record> {
        if matches!(bases, []) || matches!(bases,[base] if base.get_kind()==K::ThisExpr) {
            let current = self.stack.last().context("missing receiver")?;
            ensure!(
                (current.get_kind() == K::Constructor
                    || current.get_kind() == K::Method && !current.is_static_method())
                    && member.get_semantic_parent() == current.get_semantic_parent(),
                "member of a different object or base class"
            );
            let mut record = self.object.clone().context("missing object")?;
            if let Record::Entry(_, fields) = &mut record {
                fields.extend(args.fields.clone());
            }
            return Ok(record);
        }
        let [base] = bases else {
            bail!("unsupported object expression")
        };
        Self::check_owner(member, *base)?;
        let Data::Object(record) = lookup(*base, args)? else {
            bail!("expected an object")
        };
        Ok(record.clone())
    }

    fn check_owner(member: Entity<'a>, base: Entity<'a>) -> Result<()> {
        let t = peel(base)?
            .get_type()
            .context("object type")?
            .get_canonical_type();
        ensure!(
            !t.is_volatile_qualified()
                && t.get_kind() == TypeKind::Record
                && t.get_declaration().map(|d| d.get_canonical_entity())
                    == member
                        .get_semantic_parent()
                        .map(|d| d.get_canonical_entity()),
            "expected a direct record member"
        );
        Ok(())
    }

    pub(super) fn field_target<'b>(
        &self,
        node: Entity<'a>,
        args: &'b mut Bindings<'a>,
    ) -> Result<&'b mut Expr> {
        let bases = node.get_children();
        let field = node.get_reference().context("unresolved field")?;
        let name = field_name(field)?;
        self.inputs.note(field);
        if bases.is_empty() || matches!(&bases[..], [x] if x.get_kind() == K::ThisExpr) {
            ensure!(
                self.stack.len() == 1 && state::writable(self.stack[0]),
                "receiver write outside the assessed method"
            );
            let bits = width(field.get_type().context("missing field type")?)?;
            let initial = self.read_field(field, &bases, args, bits)?;
            return Ok(args.fields.entry(name).or_insert(initial));
        }
        let [base] = bases[..] else {
            bail!("expected a local record or this")
        };
        Self::check_owner(field, base)?;
        let slot = args.slot(base)?;
        let (decl, record) = &mut args[slot];
        ensure!(decl.get_kind() == K::VarDecl, "only local record writes");
        let Data::Object(Record::Local(fields)) = record else {
            bail!("only initialized local records can be updated")
        };
        fields
            .iter_mut()
            .find(|(n, _)| n == &name)
            .map(|(_, v)| v)
            .context("write before initialization")
    }

    pub(super) fn read_field(
        &self,
        field: Entity<'a>,
        bases: &[Entity<'a>],
        args: &Bindings<'a>,
        bits: u8,
    ) -> Result<Expr> {
        let record = self.receiver(field, bases, args)?;
        let name = field_name(field)?;
        self.inputs.note(field);
        ensure!(
            width(field.get_type().context("missing field type")?)? == bits,
            "field type changed"
        );
        match record {
            Record::Entry(prefix, mut fields) => {
                if let Some(x) = fields.remove(&name) {
                    ensure!(x.bits == bits, "inconsistent stored field type");
                    return Ok(x);
                }
                self.inputs.read(
                    format!("{prefix}{name}"),
                    bits,
                    field.get_type().is_some_and(signed),
                )
            }
            Record::Local(fields) => fields
                .into_iter()
                .find(|(k, _)| k == &name)
                .map(|(_, v)| v)
                .context("read before initialization"),
        }
    }

    pub(super) fn argument(
        &self,
        formal: Entity<'a>,
        e: Entity<'a>,
        args: &Bindings<'a>,
    ) -> Result<Data> {
        let t = e.get_type().context("argument type")?.get_canonical_type();
        if let Some(seq) = self.list_argument(e, args)? {
            return Ok(Data::Sequence(seq));
        }
        if matches!(t.get_kind(), TypeKind::ConstantArray | TypeKind::Record) {
            // A derived object binds to a reference to its base, whose
            // fields can have the same names.
            let record = |x: Entity<'a>| -> Result<Option<Entity<'a>>> {
                Ok(canonical(x.get_type().context("record type")?)?
                    .get_declaration()
                    .map(|d| d.get_canonical_entity()))
            };
            ensure!(
                record(peel(e)?)? == record(formal)?,
                "conversion to a different record"
            );
            return Ok(lookup(e, args)?.clone());
        }
        Ok(Data::Scalar(self.expression(e, args)?))
    }

    pub(super) fn index(&self, mut i: Expr, n: usize) -> Result<Expr> {
        if i.bits < 32 {
            i = cast(32, false, i);
        }
        ensure!(
            word(i.bits) && (1..=CAP).contains(&n),
            "invalid index or array extent"
        );
        if let Some(v) = evaluate::run(&i, &[]) {
            i = Expr::lit(i.bits, v);
            self.require(
                Expr::lit(1, u64::from(v < n as u64)),
                &format!("array index {v} outside 0..{n}"),
            );
        } else {
            let bound = Expr::lit(i.bits, n as u64);
            let ok = binary("<", 1, i.clone(), bound).map_err(anyhow::Error::msg)?;
            self.require(ok, &format!("array index must be in 0..{n}"));
        }
        Ok(i)
    }

    pub(super) fn element(&self, xs: &[Expr], i: Expr) -> Result<Expr> {
        let i = self.index(i, xs.len())?;
        if let Term::Const(k) = i.term {
            // Only consumed for in-bounds accesses. Every caller must also
            // discharge the check, including when it discards the result.
            return Ok(xs.get(k as usize).unwrap_or(&xs[0]).clone());
        }
        let mut out = xs[0].clone();
        for (k, v) in xs.iter().enumerate().skip(1) {
            let eq = binary("==", 1, i.clone(), Expr::lit(i.bits, k as u64))
                .map_err(anyhow::Error::msg)?;
            out = Expr::branch(eq, v.clone(), out);
        }
        Ok(out)
    }

    pub(super) fn initialize(&self, item: Entity<'a>, args: &mut Bindings<'a>) -> Result<Data> {
        let t = item.get_type().context("local type")?.get_canonical_type();
        ensure!(!t.is_volatile_qualified(), "volatile local");
        let values = item
            .get_children()
            .into_iter()
            .filter(|e| e.is_expression())
            .collect::<Vec<_>>();
        if t.get_kind() == TypeKind::ConstantArray {
            let (n, bits) = array_type(t)?;
            // A temporary in an initializer wraps the whole list.
            let init = peel(*values.last().context("expected initialized array")?)?;
            ensure!(
                init.get_kind() == K::InitListExpr,
                "expected initialized array"
            );
            let mut xs = Vec::new();
            for elem in init.get_children() {
                ensure!(elem.is_expression(), "unsupported array initializer");
                xs.push(cast(
                    bits,
                    elem.get_type().is_some_and(signed),
                    self.expression(elem, args)?,
                ));
            }
            ensure!(xs.len() <= n, "too many elements");
            xs.resize(n, Expr::lit(bits, 0));
            return Ok(Data::Array(xs));
        }
        // libclang includes non-type template arguments such as the N in
        // std::array<T, N> among the declaration's expression children.
        // The standard summaries validate the final initializer's shape.
        if t.get_kind() == TypeKind::Record
            && let Some(&init) = values.last()
            && let Some(value) = self.standard_local(t, init, args)?
        {
            return Ok(Data::Sequence(value));
        }
        let [init] = values[..] else {
            bail!("expected one initializer")
        };
        if let Some(pointer) = self.pointer_local(t, init, args)? {
            return Ok(pointer);
        }
        if t.get_kind() == TypeKind::Record {
            return self.record(t, peel(init)?, args);
        }
        let bits = width(t)?;
        let value = self.expression(init, args)?;
        ensure!(bits == value.bits, "local width");
        Ok(Data::Scalar(value))
    }

    fn record(&self, t: Type<'a>, init: Entity<'a>, args: &Bindings<'a>) -> Result<Data> {
        let decl = t
            .get_declaration()
            .and_then(|d| d.get_definition())
            .context("incomplete class")?;
        ensure!(
            matches!(decl.get_kind(), K::ClassDecl | K::StructDecl)
                && !decl
                    .get_children()
                    .iter()
                    .any(|e| matches!(e.get_kind(), K::Destructor | K::BaseSpecifier)),
            "nontrivial base, union or destructor"
        );
        let fields = t.get_fields().context("missing fields")?;
        ensure!(fields.len() <= CAP, "too many fields in a local record");
        let entry = |field: Entity<'a>, value: Expr, sign: bool| -> Result<(String, Expr)> {
            let name = field_name(field)?;
            self.inputs.note(field);
            let bits = width(field.get_type().context("unknown field type")?)?;
            Ok((name, cast(bits, sign, value)))
        };
        let record = match init.get_kind() {
            K::InitListExpr => {
                let members = init.get_children();
                ensure!(
                    fields.len() == members.len(),
                    "aggregate requires every field explicitly"
                );
                let mut out = vec![];
                for (field, x) in fields.into_iter().zip(members) {
                    out.push(entry(
                        field,
                        self.expression(x, args)?,
                        x.get_type().is_some_and(signed),
                    )?);
                }
                Record::Local(out)
            }
            K::CallExpr => {
                let ctor = init
                    .get_reference()
                    .and_then(|f| f.get_definition())
                    .context("unavailable constructor")?;
                ensure!(
                    ctor.get_kind() == K::Constructor
                        && ctor.get_semantic_parent() == Some(decl)
                        && ctor.is_in_main_file()
                        && !ctor.is_variadic()
                        && !self.stack.contains(&ctor)
                        && self.stack.len() < 32,
                    "unsupported constructor"
                );
                admit::function(ctor)?;
                self.inputs.note(ctor);
                let inputs = ctor
                    .get_arguments()
                    .context("missing constructor parameters")?;
                let values = init
                    .get_arguments()
                    .context("missing constructor arguments")?;
                ensure!(inputs.len() == values.len(), "constructor arity");
                let mut bound = Bindings::default();
                for (arg, value) in inputs.into_iter().zip(values) {
                    let x = self.argument(arg, value, args)?;
                    x.matches(arg.get_type().context("argument type")?)?;
                    bound.push((arg, x));
                }
                let members = ctor
                    .get_children()
                    .into_iter()
                    .filter(|e| !matches!(e.get_kind(), K::ParmDecl | K::TypeRef))
                    .collect::<Vec<_>>();
                let (body, initializers) =
                    members.split_last().context("constructor has no body")?;
                ensure!(
                    body.get_kind() == K::CompoundStmt
                        && body.get_children().is_empty()
                        && initializers.len() == 2 * fields.len(),
                    "expected a field-wise constructor"
                );
                // Evaluate actual arguments in the caller, then give the
                // constructor its own receiver. Only earlier fields have
                // values at the point of a member initializer.
                let mut stack = self.stack.clone();
                stack.push(ctor);
                let mut frame = Lower {
                    stack,
                    inputs: self.inputs,
                    budget: self.budget,
                    path: self.path.clone(),
                    object: Some(Record::Local(vec![])),
                };
                for (field, pair) in fields.into_iter().zip(initializers.chunks_exact(2)) {
                    ensure!(
                        pair[0].get_reference() == Some(field),
                        "initialize each field in declaration order"
                    );
                    let value = frame.expression(pair[1], &bound)?;
                    let Some(Record::Local(out)) = &mut frame.object else {
                        bail!("missing constructor receiver")
                    };
                    out.push(entry(field, value, pair[1].get_type().is_some_and(signed))?);
                }
                frame.object.context("missing constructed object")?
            }
            _ => bail!("unsupported record initialization"),
        };
        Ok(Data::Object(record))
    }
}
