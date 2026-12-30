//! Fold immutable integral storage only if the entire initializer graph
//! is constant and the word evaluation agrees with Clang at the use site.
use super::*;

impl<'a> Lower<'a, '_> {
    pub(super) fn constant_reference(
        &self,
        node: Entity<'a>,
        decl: Entity<'a>,
        n: u8,
    ) -> Result<Expr> {
        ensure!(
            decl.get_kind() == K::VarDecl
                && decl
                    .get_type()
                    .is_some_and(|t| t.get_canonical_type().is_const_qualified())
                && decl.get_semantic_parent().is_some_and(|p| {
                    p == decl.get_translation_unit().get_entity()
                        || p.get_kind() == K::Namespace
                        || matches!(p.get_kind(), K::StructDecl | K::ClassDecl)
                            && decl.get_storage_class() == Some(clang::StorageClass::Static)
                }),
            "unsupported reference {}",
            decl.get_name().unwrap_or_default()
        );
        let init: Vec<_> = decl
            .get_children()
            .into_iter()
            .filter(|e| e.is_expression())
            .collect();
        let [value] = init[..] else {
            bail!("expected one constant initializer")
        };
        admit::shared(decl)?;
        names::arithmetic(value)?;
        self.inputs.note(decl);
        // A reference in an initializer must pass these same checks in an
        // empty frame. Keep cycles and long chains out of the host stack.
        let depth = self.inputs.constant_depth.get();
        ensure!(depth < 16, "cyclic or deep constant initializer");
        let guard_count = self.inputs.checks.borrow().len();
        self.inputs.constant_depth.set(depth + 1);
        let term = self.expression(value, &Bindings::default());
        self.inputs.constant_depth.set(depth);
        let expr = cast(n, value.get_type().is_some_and(signed), term?);
        let literal = match node.evaluate() {
            Some(Value::UnsignedInteger(k)) => k,
            Some(Value::SignedInteger(k)) => k as u64,
            _ => bail!("constant initializer was not evaluated"),
        };
        let expected = Expr::lit(n, literal);
        ensure!(
            guard_count == self.inputs.checks.borrow().len()
                && lox::evaluate::run(&expr, &[]) == lox::evaluate::run(&expected, &[]),
            "constant initializer failed its independent check"
        );
        Ok(expected)
    }
}
