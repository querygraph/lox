//! Verification conditions for a scalar loop. At the head the writable
//! slots are fresh universally quantified words. Unchanged slots retain
//! their initial values. The result is asserted only at an invariant exit.
use super::*;
use clang::Clang;
use std::collections::BTreeSet;

pub(super) struct Plan {
    pub slots: Vec<String>,
    pub written: Vec<usize>,
    pub invariant: Expr,
    pub measure: Expr,
}

fn changes<'a>(s: Entity<'a>, writes: &mut Vec<Entity<'a>>) -> Result<()> {
    ensure!(
        !matches!(
            s.get_kind(),
            K::ForStmt
                | K::ForRangeStmt
                | K::DoStmt
                | K::WhileStmt
                | K::ReturnStmt
                | K::ContinueStmt
                | K::BreakStmt
        ),
        "one inductive loop with a single back edge is supported"
    );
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

pub(super) fn plan(clang: &Clang, f: Entity, rules: &[String]) -> Result<Option<Plan>> {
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
        "expected a scalar function for induction"
    );
    let mut decls = f.get_arguments().context("missing parameters")?;
    let body = f
        .get_children()
        .into_iter()
        .find(|n| n.get_kind() == K::CompoundStmt)
        .context("missing body")?;
    let mut seen = false;
    let mut writes = vec![];
    for s in body.get_children() {
        match s.get_kind() {
            K::DeclStmt if !seen => decls.extend(s.get_children()),
            K::ForStmt | K::WhileStmt if !seen => {
                let children = s.get_children();
                if s.get_kind() == K::ForStmt {
                    ensure!(
                        children.len() == 4 && children[0].get_kind() == K::DeclStmt,
                        "expected a complete for"
                    );
                    decls.extend(children[0].get_children());
                    changes(children[2], &mut writes)?;
                }
                changes(*children.last().context("loop body")?, &mut writes)?;
                seen = true;
            }
            _ if seen => changes(suffix_without_return(s)?, &mut vec![])?,
            _ => bail!("only declarations may precede an inductive loop"),
        }
    }
    ensure!(seen, "invariant without a loop");
    let mut names = BTreeSet::new();
    let mut slots = vec![];
    let mut sig = vec![];
    let mut written = vec![];
    for (i, d) in decls.iter().enumerate() {
        let name = d.get_name().context("induction needs named scalar slots")?;
        let t = d
            .get_type()
            .context("loop state type")?
            .get_canonical_type();
        ensure!(
            matches!(
                t.get_kind(),
                TypeKind::Bool | TypeKind::UInt | TypeKind::ULong | TypeKind::ULongLong
            ),
            "expected Boolean or unsigned induction state"
        );
        width(t)?;
        ensure!(
            names.insert(name.clone()) && !name.starts_with("lox_head_"),
            "ambiguous induction slot"
        );
        sig.push(format!("{} {name}", t.get_display_name()));
        slots.push(name);
        if writes.contains(d) {
            written.push(i);
        }
    }
    ensure!(!written.is_empty(), "no updated induction variable");
    let sig = sig.join(", ");
    let mut terms = vec![];
    for inv in invariants {
        terms.push(format!("({})", crate::rules::checked_expression(inv)?));
    }
    let rank = crate::rules::checked_expression(variants[0])?;
    let source = format!(
        "bool holds({sig}) {{return {};}}\nauto rank({sig}) {{return ({rank});}}\n",
        terms.join(" && ")
    );
    let mut laws = crate::frontend::parse(clang, &source, |root, _| {
        let terms = crate::frontend::select(root, &["holds".to_string(), "rank".to_string()])?;
        let ty = root
            .get_children()
            .into_iter()
            .find(|f| f.get_name().as_deref() == Some("rank"))
            .and_then(|f| f.get_result_type())
            .context("rank type")?
            .get_canonical_type();
        ensure!(
            matches!(
                ty.get_kind(),
                TypeKind::UInt | TypeKind::ULong | TypeKind::ULongLong
            ),
            "decreases requires an unsigned measure"
        );
        terms
            .into_iter()
            .map(Translation::into_total)
            .collect::<Result<Vec<_>>>()
    })?;
    let invariant = laws.remove(0).body;
    let measure = laws.remove(0).body;
    ensure!(
        invariant.bits == 1 && word(measure.bits),
        "invalid loop law"
    );
    Ok(Some(Plan {
        slots,
        written,
        invariant,
        measure,
    }))
}

// Suffix statements are checked by the executor and must not contain a
// second loop. Return in the suffix is the ordinary function exit.
fn suffix_without_return(s: Entity<'_>) -> Result<Entity<'_>> {
    ensure!(
        s.get_kind() == K::ReturnStmt,
        "an inductive loop must be followed by the result expression"
    );
    let [expr] = s.get_children()[..] else {
        bail!("expected a result")
    };
    Ok(expr)
}

impl Plan {
    fn values(&self, bindings: &Bindings) -> Result<Vec<Expr>> {
        ensure!(
            bindings.len() >= self.slots.len(),
            "induction state escaped its scope"
        );
        let mut xs = vec![];
        for (name, (decl, v)) in self.slots.iter().zip(bindings.iter()) {
            ensure!(
                decl.get_name().as_ref() == Some(name),
                "changed induction slot"
            );
            let Data::Scalar(x) = v else {
                bail!("only scalar induction state")
            };
            xs.push(x.clone());
        }
        Ok(xs)
    }
}

impl<'a> Lower<'a, '_> {
    pub(super) fn begin_induction(
        &self,
        bindings: &mut Bindings<'a>,
        test: Entity<'a>,
    ) -> Result<(Expr, Expr)> {
        let plan = self
            .inputs
            .plan
            .as_ref()
            .context("missing induction plan")?;
        ensure!(
            self.path == Expr::lit(1, 1) && self.inputs.head.borrow().is_none(),
            "expected a single top-level loop"
        );
        let initial = plan.values(bindings)?;
        self.require(
            plan.invariant.substitute(&initial),
            "loop invariant holds initially",
        );
        let offset = self.inputs.params.len();
        for &i in &plan.written {
            let x = self.inputs.read(
                format!("lox_head_{}", plan.slots[i]),
                initial[i].bits,
                false,
            )?;
            bindings[i].1 = Data::Scalar(x);
        }
        ensure!(
            offset + plan.written.len() <= 128,
            "too many state variables"
        );
        let head = plan.values(bindings)?;
        let invariant = plan.invariant.substitute(&head);
        let guard = self.under(invariant.clone()).expression(test, bindings)?;
        ensure!(guard.bits == 1, "expected Boolean loop condition");
        let step = invariant.clone().both(guard.clone());
        let exit = invariant.both(guard.not_bit());
        self.inputs.head.replace(Some(head));
        self.inputs.exit.replace(Some(exit.clone()));
        Ok((step, exit))
    }

    pub(super) fn end_induction(&self, bindings: &Bindings<'a>) -> Result<()> {
        let plan = self.inputs.plan.as_ref().context("missing loop contract")?;
        let previous = self.inputs.head.borrow();
        let head = previous.as_ref().context("missing previous state")?;
        let next = plan.values(bindings)?;
        for i in 0..next.len() {
            ensure!(
                plan.written.contains(&i) || next[i] == head[i],
                "loop changed an unquantified slot"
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
            plan.measure.substitute(head),
        )
        .map_err(anyhow::Error::msg)?;
        self.require(
            decreases,
            "loop step strictly decreases the unsigned measure",
        );
        Ok(())
    }
}
