//! A frame owns its heap, including unreachable blocks. Copies of a
//! pointer retain the block identity. Stack addresses carry a generation
//! so reusing a slot after a scope exit never revives an old reference.
use super::*;
use clang::TemplateArgument as Arg;
use std::ops::{Deref, DerefMut};

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Address {
    Null,
    Stack(usize, usize),
    Heap(usize),
}

#[derive(Clone)]
struct Allocation {
    items: Vec<Expr>,
    array: bool,
    live: Expr,
}

#[derive(Clone, Default)]
pub(super) struct Bindings<'a> {
    locals: Vec<(Entity<'a>, Data)>,
    generations: Vec<usize>,
    serial: usize,
    heap: Vec<Allocation>,
    pub(super) fields: state::Fields,
}

impl<'a> Deref for Bindings<'a> {
    type Target = [(Entity<'a>, Data)];
    fn deref(&self) -> &Self::Target {
        &self.locals
    }
}
impl<'a> DerefMut for Bindings<'a> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.locals
    }
}
impl<'a> FromIterator<(Entity<'a>, Data)> for Bindings<'a> {
    fn from_iter<T: IntoIterator<Item = (Entity<'a>, Data)>>(it: T) -> Self {
        let mut frame = Self::default();
        for pair in it {
            frame.push(pair);
        }
        frame
    }
}
impl<'a> Bindings<'a> {
    pub(super) fn push(&mut self, pair: (Entity<'a>, Data)) {
        self.serial += 1;
        self.generations.push(self.serial);
        self.locals.push(pair);
    }
    pub(super) fn slot(&self, node: Entity<'a>) -> Result<usize> {
        let base = data::peel(node)?;
        ensure!(base.get_kind() == K::DeclRefExpr, "expected a named local");
        let decl = base.get_reference().context("missing declaration")?;
        self.iter()
            .rposition(|(d, _)| *d == decl)
            .context("object outside the current frame")
    }
    fn address(&self, slot: usize) -> Address {
        Address::Stack(slot, self.generations[slot])
    }
}

pub(super) fn token(e: Entity, first: &str) -> bool {
    e.get_range()
        .and_then(|r| r.tokenize().first().map(|t| t.get_spelling()))
        .as_deref()
        == Some(first)
}

fn array_form(e: Entity) -> Result<bool> {
    let tokens = e
        .get_range()
        .context("missing allocation range")?
        .tokenize()
        .iter()
        .map(|t| t.get_spelling())
        .collect::<Vec<_>>();
    let start = tokens
        .iter()
        .position(|s| matches!(s.as_str(), "new" | "delete"))
        .context("expected new or delete")?
        + 1;
    if e.get_kind() == K::DeleteExpr {
        return Ok(tokens.get(start).is_some_and(|s| s == "["));
    }
    ensure!(
        tokens.get(start).is_some_and(|s| s != "("),
        "placement or nothrow allocation is unsupported"
    );
    Ok(tokens[start..]
        .iter()
        .take_while(|s| s.as_str() != "(" && s.as_str() != "{")
        .any(|s| s == "["))
}

fn unique(t: Type<'_>) -> Result<Option<u8>> {
    let Some(d) = t
        .get_declaration()
        .filter(|d| sequence::standard_class(*d, "unique_ptr"))
    else {
        return Ok(None);
    };
    let args = d
        .get_template_arguments()
        .context("expected unique_ptr specialization")?;
    let [Arg::Type(elem), Arg::Type(deleter)] = args[..] else {
        bail!("unsupported unique_ptr shape")
    };
    ensure!(
        deleter
            .get_declaration()
            .is_some_and(|d| sequence::standard_class(d, "default_delete")),
        "custom deleter"
    );
    Ok(Some(width(elem)?))
}

fn unique_call(node: Entity<'_>, name: &str) -> bool {
    node.get_kind() == K::CallExpr
        && node.get_reference().is_some_and(|m| {
            m.get_name().as_deref() == Some(name)
                && m.is_in_system_header()
                && m.get_semantic_parent()
                    .is_some_and(|d| sequence::standard_class(d, "unique_ptr"))
        })
}

fn unique_base(node: Entity<'_>) -> Result<Entity<'_>> {
    let children = node.get_children();
    let first = children.first().context("missing owner")?;
    if first.get_kind() == K::MemberRefExpr {
        let [base] = first.get_children()[..] else {
            bail!("expected an owner")
        };
        Ok(base)
    } else {
        Ok(*first)
    }
}

fn bit(x: bool) -> Expr {
    Expr::lit(1, u64::from(x))
}

impl<'a> Lower<'a, '_> {
    fn allocate(&self, frame: &mut Bindings<'a>, array: bool, items: Vec<Expr>) -> Result<Address> {
        ensure!(
            self.inputs.plan.is_none(),
            "inductive heap summaries are not supported"
        );
        ensure!(frame.heap.len() < data::CAP, "allocation budget exhausted");
        self.inputs
            .assumptions
            .borrow_mut()
            .insert("ordinary allocation succeeds, with standard new and delete".into());
        let address = Address::Heap(frame.heap.len());
        frame.heap.push(Allocation {
            items,
            array,
            live: bit(true),
        });
        Ok(address)
    }

    fn new_block(&self, node: Entity<'a>, frame: &mut Bindings<'a>) -> Result<Address> {
        let pointee = node
            .get_type()
            .and_then(|t| t.get_pointee_type())
            .context("new target")?;
        let bits = width(pointee)?;
        let array = array_form(node)?;
        let args = node
            .get_children()
            .into_iter()
            .filter(|d| d.is_expression())
            .collect::<Vec<_>>();
        let value = |x: Entity<'a>| -> Result<Expr> {
            Ok(cast(
                bits,
                x.get_type().is_some_and(signed),
                self.expression(x, frame)?,
            ))
        };
        let mut items = vec![];
        if array {
            let [count, init] = args[..] else {
                bail!("new[] requires a bound and an initializer")
            };
            let size = self.expression(count, frame)?;
            let n = usize::try_from(
                lox::evaluate::run(&size, &[]).context("expected constant allocation size")?,
            )?;
            ensure!(
                (1..=data::CAP).contains(&n) && init.get_kind() == K::InitListExpr,
                "expected fixed initialized new[]"
            );
            for x in init.get_children() {
                items.push(value(x)?);
            }
            ensure!(items.len() <= n, "too many array initializers");
            items.resize(n, Expr::lit(bits, 0));
        } else {
            let [x] = args[..] else {
                bail!("new needs one explicit initializer")
            };
            items.push(value(x)?);
        }
        self.allocate(frame, array, items)
    }

    fn release(&self, frame: &mut Bindings<'a>, address: Address, array: bool, reason: &str) {
        if address == Address::Null {
            return;
        }
        let (live, paired) = match address {
            Address::Heap(i) => (frame.heap[i].live.clone(), frame.heap[i].array == array),
            _ => (bit(true), false),
        };
        let ok = Expr::app(
            1,
            "validDelete",
            vec![
                bit(matches!(address, Address::Heap(_))),
                live.clone(),
                bit(paired),
            ],
        );
        self.require(ok, reason);
        if let Address::Heap(i) = address {
            frame.heap[i].live = Expr::app(1, "afterDelete", vec![live, bit(true)]);
        }
    }

    pub(super) fn leave(&self, frame: &mut Bindings<'a>, base: usize) {
        for i in (base..frame.len()).rev() {
            if let Data::Unique(addr) = frame[i].1 {
                self.release(
                    frame,
                    addr,
                    false,
                    "unique_ptr destruction requires a live scalar allocation",
                );
            }
        }
        frame.locals.truncate(base);
        frame.generations.truncate(base);
    }

    pub(super) fn finish(&self, frame: &mut Bindings<'a>) {
        if self.stack.len() == 1 {
            self.inputs
                .returns
                .borrow_mut()
                .record(&self.path, std::mem::take(&mut frame.fields));
            if self.inputs.plan.is_some() {
                self.inputs.exits.borrow_mut().push(self.path.clone());
            }
        }
        self.leave(frame, 0);
        for (i, block) in frame.heap.iter().enumerate() {
            let freed = Expr::app(1, "inv1", vec![block.live.clone()]);
            self.require(
                freed,
                &format!("allocation {i} must be released before return"),
            );
        }
    }

    fn check_address(&self, frame: &Bindings<'a>, addr: Address) {
        let (live, generation, why) = match addr {
            Address::Null => (bit(false), false, "null pointer dereference"),
            Address::Stack(i, g) => (
                bit(i < frame.len()),
                frame.generations.get(i) == Some(&g),
                "access outside the lifetime of a local",
            ),
            Address::Heap(i) => (
                frame.heap[i].live.clone(),
                true,
                "access after deallocation",
            ),
        };
        self.require(
            Expr::app(
                1,
                "validAccess",
                vec![bit(addr != Address::Null), live, bit(generation)],
            ),
            why,
        );
    }

    pub(super) fn read_address(
        &self,
        frame: &Bindings<'a>,
        addr: Address,
        index: Option<Expr>,
        bits: u8,
    ) -> Result<Expr> {
        self.check_address(frame, addr);
        let items = match addr {
            Address::Heap(i) => &frame.heap[i].items[..],
            Address::Stack(i, g) if frame.generations.get(i) == Some(&g) => match &frame[i].1 {
                Data::Scalar(x) => std::slice::from_ref(x),
                Data::Array(a) => &a[..],
                _ => bail!("unsupported referent"),
            },
            _ => return Ok(Expr::lit(bits, 0)),
        };
        ensure!(
            items.first().is_some_and(|x| x.bits == bits),
            "mismatched pointer type"
        );
        match index {
            Some(i) => self.element(items, i),
            None => Ok(items[0].clone()),
        }
    }

    pub(super) fn store_address(
        &self,
        frame: &mut Bindings<'a>,
        addr: Address,
        index: Option<Expr>,
        value: Expr,
    ) -> Result<()> {
        let items = match addr {
            Address::Heap(i) => &mut frame.heap[i].items[..],
            Address::Stack(i, g) if frame.generations.get(i) == Some(&g) => match &mut frame[i].1 {
                Data::Scalar(x) => std::slice::from_mut(x),
                Data::Array(a) => &mut a[..],
                _ => bail!("unsupported referent"),
            },
            _ => return Ok(()), // the liveness check is already pending
        };
        self.store_items(items, index, value)
    }

    pub(super) fn address_of(&self, node: Entity<'a>, frame: &Bindings<'a>) -> Result<Address> {
        let node = data::peel(node)?;
        if node.get_kind() == K::UnaryOperator && token(node, "*") {
            let [p] = node.get_children()[..] else {
                bail!("expected one pointer")
            };
            return self.pointer(p, frame);
        }
        if unique_call(node, "operator*") {
            return self.owner(node, frame);
        }
        let i = frame.slot(node)?;
        match frame[i].1 {
            Data::Reference(a) => Ok(a),
            Data::Scalar(_) | Data::Array(_) => Ok(frame.address(i)),
            _ => bail!("only addresses of local words and arrays"),
        }
    }

    fn owner(&self, node: Entity<'a>, frame: &Bindings<'a>) -> Result<Address> {
        let i = frame.slot(unique_base(node)?)?;
        let Data::Unique(addr) = frame[i].1 else {
            bail!("missing unique owner")
        };
        Ok(addr)
    }

    pub(super) fn pointer(&self, node: Entity<'a>, frame: &Bindings<'a>) -> Result<Address> {
        let p = data::peel(node)?;
        if p.get_kind() == K::NullPtrLiteralExpr {
            return Ok(Address::Null);
        }
        if p.get_kind() == K::UnaryOperator && token(p, "&") {
            let [x] = p.get_children()[..] else {
                bail!("missing addressed word")
            };
            let address = self.address_of(x, frame)?;
            // Taking the address does not erase the lvalue's evaluation.
            // In particular &*p still requires a valid indirection.
            if !matches!(address, Address::Stack(i, g) if frame.generations.get(i) == Some(&g)) {
                self.check_address(frame, address);
            }
            return Ok(address);
        }
        if unique_call(p, "get") {
            return self.owner(p, frame);
        }
        let i = frame.slot(p)?;
        match frame[i].1 {
            Data::Raw(addr) => Ok(addr),
            Data::Array(_) => Ok(frame.address(i)),
            _ => bail!("not a local pointer"),
        }
    }

    fn pointer_value(&self, node: Entity<'a>, frame: &mut Bindings<'a>) -> Result<Address> {
        let p = data::peel(node)?;
        if p.get_kind() == K::NewExpr {
            return self.new_block(p, frame);
        }
        if unique_call(p, "release") {
            let addr = self.owner(p, frame)?;
            let i = frame.slot(unique_base(p)?)?;
            frame[i].1 = Data::Unique(Address::Null);
            return Ok(addr);
        }
        self.pointer(p, frame)
    }

    fn take_owner(&self, node: Entity<'a>, frame: &mut Bindings<'a>) -> Result<Address> {
        let moved = data::peel(node)?;
        ensure!(
            moved.get_kind() == K::CallExpr
                && moved
                    .get_reference()
                    .is_some_and(|f| sequence::standard_class(f, "move")),
            "expected std::move of a unique_ptr"
        );
        let args = moved.get_arguments().context("move source")?;
        let [src] = args[..] else { bail!("move arity") };
        let i = frame.slot(src)?;
        let Data::Unique(addr) = frame[i].1 else {
            bail!("expected unique_ptr move")
        };
        frame[i].1 = Data::Unique(Address::Null);
        Ok(addr)
    }

    pub(super) fn pointer_local(
        &self,
        t: Type<'a>,
        init: Entity<'a>,
        frame: &mut Bindings<'a>,
    ) -> Result<Option<Data>> {
        if t.get_kind() == TypeKind::Pointer {
            width(t.get_pointee_type().context("unknown pointer type")?)?;
            return Ok(Some(Data::Raw(self.pointer_value(init, frame)?)));
        }
        if t.get_kind() == TypeKind::LValueReference {
            let referent = t
                .get_pointee_type()
                .context("unknown reference type")?
                .get_canonical_type();
            let bits = width(referent)?;
            let source = data::peel(init)?;
            let source_type = source
                .get_type()
                .context("untyped initializer")?
                .get_canonical_type();
            // A converted scalar and a scalar prvalue have their own
            // lifetime-extended storage. The const local slot itself can
            // represent it, including when its address is later observed.
            let temporary = source_type.get_kind() != referent.get_kind()
                || match source.get_kind() {
                    K::IntegerLiteral
                    | K::BoolLiteralExpr
                    | K::CharacterLiteral
                    | K::BinaryOperator => true,
                    K::UnaryOperator => !token(source, "*"),
                    K::CallExpr => source
                        .get_reference()
                        .and_then(|f| f.get_result_type())
                        .is_some_and(|t| width(t).is_ok()),
                    _ => false,
                };
            if referent.is_const_qualified() && temporary {
                let value = self.expression(init, frame)?;
                ensure!(value.bits == bits, "reference initializer width");
                return Ok(Some(Data::Scalar(value)));
            }
            let addr = self.address_of(init, frame)?;
            self.check_address(frame, addr);
            return Ok(Some(Data::Reference(addr)));
        }
        let Some(bits) = unique(t)? else {
            return Ok(None);
        };
        let init = data::peel(init)?;
        let target = init.get_reference().context("owner initializer")?;
        ensure!(
            init.get_kind() == K::CallExpr && target.is_in_system_header(),
            "expected a standard unique_ptr constructor"
        );
        let args = init.get_arguments().context("owner operands")?;
        let addr = if sequence::standard_class(target, "make_unique") {
            let v = match args.as_slice() {
                [] => Expr::lit(bits, 0),
                [x] => cast(
                    bits,
                    x.get_type().is_some_and(signed),
                    self.expression(*x, frame)?,
                ),
                _ => bail!("make_unique expects a scalar initializer"),
            };
            self.allocate(frame, false, vec![v])?
        } else {
            ensure!(
                target.get_kind() == K::Constructor
                    && target
                        .get_semantic_parent()
                        .is_some_and(|d| sequence::standard_class(d, "unique_ptr")),
                "unsupported unique_ptr factory"
            );
            match args.as_slice() {
                [] => Address::Null,
                [x] if x
                    .get_reference()
                    .is_some_and(|f| sequence::standard_class(f, "move")) =>
                {
                    self.take_owner(*x, frame)?
                }
                [x] => self.pointer_value(*x, frame)?,
                _ => bail!("custom unique_ptr construction"),
            }
        };
        Ok(Some(Data::Unique(addr)))
    }

    pub(super) fn memory_statement(
        &self,
        node: Entity<'a>,
        frame: &mut Bindings<'a>,
    ) -> Result<bool> {
        if node.get_kind() == K::DeleteExpr {
            let [expr] = node.get_children()[..] else {
                bail!("delete expects a pointer")
            };
            let addr = self.pointer(expr, frame)?;
            self.release(
                frame,
                addr,
                array_form(node)?,
                "delete must match a live allocation and its array form",
            );
            return Ok(true);
        }
        if unique_call(node, "release") {
            self.pointer_value(node, frame)?;
            return Ok(true);
        }
        if unique_call(node, "swap") {
            let i = frame.slot(unique_base(node)?)?;
            let args = node.get_arguments().context("swap arguments")?;
            let [other] = args[..] else {
                bail!("swap arity")
            };
            let j = frame.slot(other)?;
            let (Data::Unique(a), Data::Unique(b)) = (&frame[i].1, &frame[j].1) else {
                bail!("expected two local owners")
            };
            let (a, b) = (*a, *b);
            frame[i].1 = Data::Unique(b);
            frame[j].1 = Data::Unique(a);
            return Ok(true);
        }
        if unique_call(node, "operator=") {
            let i = frame.slot(unique_base(node)?)?;
            let rhs = *node.get_children().last().context("owner assignment")?;
            let value = if data::peel(rhs)?.get_kind() == K::NullPtrLiteralExpr {
                Address::Null
            } else {
                self.take_owner(rhs, frame)?
            };
            // Move assignment releases the source first, including on a
            // self-move. Look up the destination only after that transfer.
            let old = self.owner(node, frame)?;
            frame[i].1 = Data::Unique(value);
            self.release(
                frame,
                old,
                false,
                "assignment must release a live allocation",
            );
            return Ok(true);
        }
        if unique_call(node, "reset") {
            let i = frame.slot(unique_base(node)?)?;
            let args = node.get_arguments().context("reset arguments")?;
            let new = match args.as_slice() {
                [] => Address::Null,
                [x] if x.get_range().is_none() => Address::Null,
                [x] => self.pointer_value(*x, frame)?,
                _ => bail!("reset expects a pointer"),
            };
            // The argument may itself be p.release(). In that case p
            // no longer owns the allocation when reset begins.
            let old = self.owner(node, frame)?;
            frame[i].1 = Data::Unique(new);
            self.release(frame, old, false, "reset must release a live allocation");
            return Ok(true);
        }
        if node.get_kind() == K::BinaryOperator
            && let [lhs, rhs] = node.get_children()[..]
            && lhs
                .get_type()
                .is_some_and(|t| t.get_canonical_type().get_kind() == TypeKind::Pointer)
        {
            ensure!(
                execute::operator(node, lhs, rhs)? == "=",
                "pointer arithmetic is unsupported"
            );
            let i = frame.slot(lhs)?;
            ensure!(
                matches!(frame[i].1, Data::Raw(_)),
                "assign only a local pointer"
            );
            frame[i].1 = Data::Raw(self.pointer_value(rhs, frame)?);
            return Ok(true);
        }
        Ok(false)
    }

    pub(super) fn unique_read(
        &self,
        node: Entity<'a>,
        frame: &Bindings<'a>,
        bits: u8,
    ) -> Result<Option<Expr>> {
        if unique_call(node, "operator*") {
            let addr = self.owner(node, frame)?;
            return Ok(Some(self.read_address(frame, addr, None, bits)?));
        }
        if unique_call(node, "operator bool") {
            return Ok(Some(bit(self.owner(node, frame)? != Address::Null)));
        }
        Ok(None)
    }
}
