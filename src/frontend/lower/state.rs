//! Effects of an instance method on its own scalar fields. Each returning
//! path contributes its final store. A path without a write keeps the input.
use super::*;
use std::collections::BTreeMap;

pub(super) type Fields = BTreeMap<String, Expr>;

#[derive(Default)]
pub(super) struct Returns {
    updates: BTreeMap<String, Vec<(Expr, Expr)>>,
}

impl Returns {
    pub(super) fn record(&mut self, guard: &Expr, fields: Fields) {
        for (field, value) in fields {
            self.updates
                .entry(format!("this->{field}"))
                .or_default()
                .push((guard.clone(), value));
        }
    }

    /// Rebind the post-state to the same sorted input slots as the result,
    /// independently of the order in which fields were read or assigned.
    pub(super) fn finalize(
        self,
        params: &[Input],
        renaming: &[Expr],
    ) -> Result<Vec<(usize, Expr)>> {
        let mut outputs = vec![];
        for (path, assignments) in self.updates {
            let slot = params
                .iter()
                .position(|p| p.path == path)
                .context("missing entry field for a method effect")?;
            let bits = params[slot].bits;
            let mut final_value = Expr::arg(bits, slot);
            for (guard, value) in assignments {
                ensure!(value.bits == bits, "field width changed during the call");
                final_value = Expr::branch(
                    guard.substitute(renaming),
                    value.substitute(renaming),
                    final_value,
                );
                execute::check_size(&final_value)?;
            }
            outputs.push((slot, final_value));
        }
        Ok(outputs)
    }
}

pub(super) fn is_instance(f: Entity) -> bool {
    f.get_kind() == K::Method && !f.is_static_method()
}

pub(super) fn writable(f: Entity) -> bool {
    is_instance(f) && !f.is_const_method()
}

pub(super) fn check_formals(f: Entity) -> Result<()> {
    // A reference or a view could alias this. Such parameters need an
    // alias model before reading them after a store is sound.
    for param in f.get_arguments().context("missing method parameters")? {
        let t = param
            .get_type()
            .context("missing formal type")?
            .get_canonical_type();
        ensure!(
            width(t).is_ok(),
            "mutating methods require scalar parameters passed by value"
        );
    }
    Ok(())
}
