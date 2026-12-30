//! Functions the compiler provides. They have no definition, so each one
//! needs a meaning here.
use super::*;
use lox::integer::{ones, swap, zeros};

const PREFIX: &str = "__builtin_";

/// Undefined behavior by request.
pub(super) fn unreachable(call: Entity) -> bool {
    call.get_reference().is_some_and(|f| {
        f.get_name().as_deref() == Some("__builtin_unreachable") || standard_class(f, "unreachable")
    })
}

impl<'a> Lower<'a, '_> {
    /// The value of a call, or None if this is an ordinary function.
    pub(super) fn builtin(
        &self,
        callee: Entity<'a>,
        values: &[Entity<'a>],
        args: &Bindings<'a>,
    ) -> Result<Option<Expr>> {
        let Some(f) = callee.get_reference() else {
            return Ok(None);
        };
        let name = f.get_name().unwrap_or_default();
        let Some(name) = name.strip_prefix(PREFIX) else {
            return Ok(None);
        };
        // A program can only declare one of these to change it. The implicit
        // declaration has nothing in front of its name.
        ensure!(
            f.get_range().map(|r| r.get_start()) == f.get_location(),
            "unsupported declaration of {PREFIX}{name}"
        );
        let words = values
            .iter()
            .map(|x| self.expression(*x, args))
            .collect::<Result<Vec<_>>>()?;
        for x in &words {
            // Counting repeats its argument once for every bit.
            ensure!(
                execute::size(x)? * usize::from(x.bits) <= 4096,
                Limit("symbolic expression exceeds the expansion limit")
            );
        }
        // The suffixes l and ll name the type of the argument.
        let family = name.trim_end_matches('l');
        let value = match (family, &words[..]) {
            // The second argument is advice for the optimizer.
            ("expect", [x, _]) => x.clone(),
            ("popcount", [x]) => ones(x),
            ("ctz" | "clz", [x]) => {
                let count = zeros(x.clone(), family == "clz");
                let some = count.condition.context("missing condition")?;
                self.require(execute::constant(some), count.reason);
                count.value
            }
            ("bswap32" | "bswap64", [x]) => swap(x).map_err(anyhow::Error::msg)?,
            _ => bail!("unsupported compiler function {PREFIX}{name}"),
        };
        Ok(Some(execute::constant(value)))
    }
}
