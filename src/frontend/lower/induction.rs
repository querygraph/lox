//! Verification conditions for one loop. At its head the variables it
//! assigns to have fresh, universally quantified values. An arbitrary round
//! starts there. It ends at the head again, with the invariant and a smaller
//! measure, or it leaves the loop. The result matters where the function
//! returns, from the loop or after it.
use super::*;
use std::collections::BTreeSet;

/// A scalar variable that lives when the loop starts.
struct Slot {
    position: usize,
    name: String,
    bits: u8,
    signed: bool,
    written: bool,
}

pub(super) struct Plan<'a> {
    /// The only loop at the top level of the body.
    target: Entity<'a>,
    /// All variables at its head.
    decls: Vec<Entity<'a>>,
    slots: Vec<Slot>,
    /// Predicates on the slots, followed by the entry values of parameters.
    entries: Vec<String>,
    invariant: Expr,
    measure: Expr,
}

/// Collect the variables that a statement assigns to by name. A write by any
/// other way shows up as a changed variable at the end of a round.
fn changes<'a>(s: Entity<'a>, writes: &mut Vec<Entity<'a>>) -> Result<()> {
    let children = s.get_children();
    if matches!(
        s.get_kind(),
        K::UnaryOperator | K::CompoundAssignOperator | K::BinaryOperator
    ) && let Some(x) = children.first()
        && let Some(r) = data::peel(*x)?.get_reference()
    {
        let write = match s.get_kind() {
            K::BinaryOperator => execute::operator(s, *x, children[1])? == "=",
            K::UnaryOperator => s
                .get_range()
                .context("missing unary range")?
                .tokenize()
                .iter()
                .any(|t| matches!(t.get_spelling().as_str(), "++" | "--")),
            _ => true,
        };
        if write {
            writes.push(r);
        }
    }
    for c in children {
        changes(c, writes)?;
    }
    Ok(())
}

/// The scalar type of a variable, or None if the laws cannot name it.
fn scalar<'a>(d: Entity<'a>) -> Option<Type<'a>> {
    let t = d.get_type()?.get_canonical_type();
    let t = if d.get_kind() == K::ParmDecl {
        data::canonical(t).ok()?
    } else {
        t
    };
    width(t).is_ok().then(|| holder(t))
}

pub(super) fn plan<'a>(
    clang: &crate::frontend::Reader,
    f: Entity<'a>,
    rules: &[String],
) -> Result<Option<Plan<'a>>> {
    let invariants = rules
        .iter()
        .filter_map(|s| s.strip_prefix("invariant "))
        .collect::<Vec<_>>();
    let variants = rules
        .iter()
        .filter_map(|s| s.strip_prefix("decreases "))
        .collect::<Vec<_>>();
    if invariants.is_empty() && variants.is_empty() {
        return Ok(None);
    }
    ensure!(
        !invariants.is_empty() && variants.len() == 1,
        "provide at least one invariant and one decreases expression"
    );
    ensure!(
        f.get_kind() == K::FunctionDecl || f.is_static_method(),
        "expected a function without a receiver for induction"
    );
    let mut decls = f.get_arguments().context("missing parameters")?;
    let formals = decls.len();
    let body = f
        .get_children()
        .into_iter()
        .find(|n| n.get_kind() == K::CompoundStmt)
        .context("missing body")?;
    let mut target = None;
    let mut writes = vec![];
    for s in body.get_children() {
        match s.get_kind() {
            K::DeclStmt if target.is_none() => decls.extend(s.get_children()),
            K::ForStmt | K::WhileStmt | K::DoStmt => {
                ensure!(
                    target.is_none(),
                    "an invariant needs a single loop at the top level"
                );
                if s.get_kind() == K::ForStmt {
                    let init = s.get_children().into_iter().next();
                    let init = init.filter(|e| e.get_kind() == K::DeclStmt);
                    decls.extend(init.context("expected for variable")?.get_children());
                }
                changes(s, &mut writes)?;
                target = Some(s);
            }
            _ => (),
        }
    }
    let target = target.context("invariant without a loop at the top level")?;
    let mut names = BTreeSet::new();
    let (mut slots, mut entries) = (vec![], vec![]);
    let (mut sig, mut old) = (vec![], vec![]);
    for (position, d) in decls.iter().enumerate() {
        let name = d.get_name().unwrap_or_default();
        ensure!(
            !name.is_empty() && !name.starts_with("lox_") && names.insert(name.clone()),
            "variables of an inductive loop need distinct names"
        );
        let Some(t) = scalar(*d) else { continue };
        let ty = t.get_display_name();
        sig.push(format!("{ty} {name}"));
        if position < formals {
            old.push(format!("{ty} lox_old_{name}"));
            entries.push(name.clone());
        }
        slots.push(Slot {
            position,
            bits: width(t)?,
            signed: signed(t),
            written: writes.contains(d),
            name,
        });
    }
    ensure!(
        slots.iter().any(|s| s.written),
        "no updated induction variable"
    );
    sig.extend(old);
    let sig = sig.join(", ");
    let entry = regex::Regex::new(r"\bold\s*\(\s*([A-Za-z_]\w*)\s*\)")?;
    let law = |text: &str| -> Result<String> {
        ensure!(!text.contains("lox_"), "reserved name in a loop law");
        let text = crate::rules::checked_expression(text)?;
        Ok(format!("({})", entry.replace_all(text, "lox_old_$1")))
    };
    let terms = invariants
        .into_iter()
        .map(law)
        .collect::<Result<Vec<_>>>()?;
    let source = format!(
        "bool holds({sig}) {{return {};}}\nauto rank({sig}) {{return {};}}\n",
        terms.join(" && "),
        law(variants[0])?
    );
    let mut laws = clang
        .parse(&source, |root, _| {
            crate::frontend::select(root, &["holds".to_string(), "rank".to_string()])
        })
        .context("invalid loop law")?;
    if let Some(why) = laws
        .iter()
        .flat_map(|t| &t.obligations)
        .find_map(|o| o.outside())
    {
        bail!("invalid loop law: {why}");
    }
    // Where the invariant has no value, it does not hold. The measure is a
    // function on words. Any strict decrease of one ends the loop.
    let holds = laws.remove(0);
    let invariant = Obligation::conjunction(&holds.obligations).both(holds.code.body);
    let measure = promoted(false, laws.remove(0).code.body);
    ensure!(invariant.bits == 1, "expected a Boolean invariant");
    Ok(Some(Plan {
        target,
        decls,
        slots,
        entries,
        invariant,
        measure,
    }))
}

impl<'a> Lower<'a, '_> {
    /// Does this contract speak about the loop?
    pub(super) fn inductive(&self, stmt: Entity<'a>) -> bool {
        let plan = self.inputs.plan.as_ref();
        self.stack.len() == 1 && plan.is_some_and(|p| p.target == stmt)
    }

    /// What the laws can name: scalars now, and parameters at the entry.
    fn state(&self, plan: &Plan<'a>, bindings: &Bindings<'a>) -> Result<Vec<Expr>> {
        ensure!(
            bindings.iter().map(|(d, _)| d).eq(&plan.decls),
            "induction state escaped its scope"
        );
        let now = plan.slots.iter().map(|s| match &bindings[s.position].1 {
            Data::Scalar(x) => Ok(x.clone()),
            _ => bail!("{} is no scalar", s.name),
        });
        let entry = plan.entries.iter().map(|name| {
            let all = &self.inputs.params;
            let i = all.iter().position(|p| p.path == *name);
            let i = i.context("missing entry value")?;
            Ok(Expr::arg(all[i].bits, i))
        });
        now.chain(entry).collect()
    }

    /// The invariant at an arbitrary head. The frame moves there.
    pub(super) fn begin_induction(&self, bindings: &mut Bindings<'a>) -> Result<Expr> {
        let plan = self.inputs.plan.as_ref();
        let plan = plan.context("missing induction plan")?;
        let initial = self.state(plan, bindings)?;
        self.require(
            plan.invariant.substitute(&initial),
            "loop invariant holds initially",
        );
        for s in plan.slots.iter().filter(|s| s.written) {
            let x = self
                .inputs
                .read(format!("lox_head_{}", s.name), s.bits, s.signed)?;
            bindings[s.position].1 = Data::Scalar(x);
        }
        let head = self.state(plan, bindings)?;
        self.inputs.head.replace(Some(bindings.clone()));
        Ok(plan.invariant.substitute(&head))
    }

    /// The end of a round that does not leave the loop.
    pub(super) fn end_induction(&self, bindings: &Bindings<'a>) -> Result<()> {
        let plan = self.inputs.plan.as_ref().context("missing loop contract")?;
        let head = self.inputs.head.borrow();
        let head = head.as_ref().context("missing previous state")?;
        let next = self.state(plan, bindings)?;
        for (i, (_, value)) in bindings.iter().enumerate() {
            let written = plan.slots.iter().any(|s| s.written && s.position == i);
            ensure!(
                written || *value == head[i].1,
                "the loop changes {}, but not by a plain assignment",
                plan.decls[i].get_name().unwrap_or_default()
            );
        }
        self.require(
            plan.invariant.substitute(&next),
            "loop step preserves the invariant",
        );
        let decreases = binary(
            "<",
            1,
            plan.measure.substitute(&next),
            plan.measure.substitute(&self.state(plan, head)?),
        )
        .map_err(anyhow::Error::msg)?;
        self.require(
            decreases,
            "loop step strictly decreases the unsigned measure",
        );
        Ok(())
    }
}
