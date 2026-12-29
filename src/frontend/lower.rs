//! Typed C++ to the executable AnTT fragment. All inputs are explicit.
//! In particular a read of a field of the receiver is a projection of
//! an initialized object, not a fresh variable on each use.
use anyhow::{Context, Result, bail, ensure};
use clang::{Entity, EntityKind as K, EvaluationResult as Value, Type, TypeKind};
use lox::{
    ir::{Expr, Function},
    layout::word,
    ops::{binary, convert},
};
use std::cell::{Cell, RefCell};

fn width(t: Type) -> Result<u8> {
    let t = t.get_canonical_type();
    ensure!(!t.is_volatile_qualified(), "volatile access");
    match t.get_kind() {
        TypeKind::Bool => Ok(1),
        TypeKind::UInt | TypeKind::ULong | TypeKind::ULongLong => {
            let n = (t
                .get_sizeof()
                .map_err(|_| anyhow::anyhow!("incomplete type"))?
                * 8) as u8;
            ensure!(word(n), "unsupported width {n}");
            Ok(n)
        }
        _ => bail!("unsupported type {}", t.get_display_name()),
    }
}

mod data;
use data::{Data, Record};
type Bindings<'a> = Vec<(Entity<'a>, Data)>;

/// Paths are identities in the C++ source. Two occurrences of the same
/// path must refer to the same entry value, even in an inlined callee.
#[derive(Clone, Debug, serde::Serialize)]
pub struct Input {
    pub path: String,
    pub bits: u8,
}

pub struct Translation {
    pub code: Function,
    pub inputs: Vec<Input>,
    pub obligations: Vec<Obligation>,
    pub domain: Vec<String>,
}

#[derive(Clone)]
pub struct Obligation {
    pub description: String,
    pub condition: Expr,
}

impl Translation {
    pub fn into_total(self) -> Result<Function> {
        if let Some(o) = self.obligations.first() {
            bail!("requires a safety proof ({}), use assess", o.description);
        }
        Ok(self.code)
    }
}

struct ContextInputs {
    params: Vec<Input>,
    projections: RefCell<Vec<Input>>,
    checks: RefCell<Vec<Obligation>>,
}

impl ContextInputs {
    fn read(&self, path: String, bits: u8) -> Result<Expr> {
        let mut fields = self.projections.borrow_mut();
        let index = if let Some(i) = fields.iter().position(|f| f.path == path) {
            ensure!(fields[i].bits == bits, "inconsistent types for {path}");
            i
        } else {
            ensure!(fields.len() < 128, "too many record fields");
            fields.push(Input { path, bits });
            fields.len() - 1
        };
        Ok(Expr::arg(bits, self.params.len() + index))
    }
}

struct Lower<'a, 's> {
    stack: Vec<Entity<'a>>,
    budget: &'s Cell<usize>,
    inputs: &'s ContextInputs,
    path: Expr,
    object: Option<Record>,
}

impl<'a> Lower<'a, '_> {
    fn under(&self, test: Expr) -> Self {
        Self {
            stack: self.stack.clone(),
            budget: self.budget,
            inputs: self.inputs,
            path: self.path.clone().both(test),
            object: self.object.clone(),
        }
    }

    fn require(&self, condition: Expr, description: &str) {
        let condition = Expr::branch(self.path.clone(), condition, Expr::lit(1, 1));
        if condition != Expr::lit(1, 1) {
            self.inputs.checks.borrow_mut().push(Obligation {
                description: description.to_owned(),
                condition,
            });
        }
    }

    fn expression(&self, node: Entity<'a>, args: &[(Entity<'a>, Data)]) -> Result<Expr> {
        let budget = self.budget.get();
        ensure!(budget > 0, "word expression is too large");
        self.budget.set(budget - 1);
        let kind = node.get_kind();
        let t = node.get_type().context("expression without type")?;
        if kind == K::DeclRefExpr
            && let Some(r) = node.get_reference()
            && let Some((v, _)) = r.get_enum_constant_value()
        {
            let bits = (t.get_sizeof().unwrap_or(0) * 8) as u8;
            ensure!(word(bits) && v >= 0, "unsupported enum constant");
            return Ok(Expr::lit(bits, v as u64));
        }
        if kind == K::IntegerLiteral || kind == K::BoolLiteralExpr {
            let value = match node.evaluate() {
                Some(Value::UnsignedInteger(x)) => x,
                Some(Value::SignedInteger(x)) if x >= 0 => x as u64,
                _ => bail!("invalid literal"),
            };
            let bits = if kind == K::BoolLiteralExpr {
                1
            } else {
                (t.get_sizeof().unwrap_or(0) * 8) as u8
            };
            ensure!(bits == 1 || word(bits), "unsupported literal width");
            return Ok(Expr::lit(bits, value));
        }
        let n = width(t)?;
        let children: Vec<_> = node
            .get_children()
            .into_iter()
            .filter(|e| e.get_kind() != K::TypeRef)
            .collect();
        let read = |e: &Entity<'a>| self.expression(*e, args);
        match (kind, children.as_slice()) {
            (K::MemberRefExpr, bases) => {
                let field = node.get_reference().context("unresolved member")?;
                self.read_field(field, bases, args, n)
            }
            (K::ArraySubscriptExpr, [array, index]) => {
                let Data::Array(xs) = data::lookup(*array, args)? else {
                    bail!("expected an array with known bound")
                };
                ensure!(xs[0].bits == n, "element type mismatch");
                self.element(xs, read(index)?)
            }
            (K::DeclRefExpr, _) => {
                let r = node.get_reference().context("unresolved reference")?;
                if let Some((_, Data::Scalar(x))) = args.iter().rev().find(|(a, _)| *a == r) {
                    ensure!(x.bits == n, "inconsistent binding");
                    return Ok(x.clone());
                }
                if r.get_kind() == K::VarDecl
                    && t.get_canonical_type().is_const_qualified()
                    && r.get_semantic_parent() == Some(r.get_translation_unit().get_entity())
                {
                    let init: Vec<_> = r
                        .get_children()
                        .into_iter()
                        .filter(|e| e.get_kind() != K::TypeRef)
                        .collect();
                    if let [value] = init.as_slice() {
                        // Only implicit promotions of a literal. Never follow
                        // references through arbitrary global initializers.
                        let mut leaf = *value;
                        while leaf.get_kind() == K::UnexposedExpr {
                            let [child] = leaf.get_children()[..] else {
                                bail!("expected literal initializer");
                            };
                            leaf = child;
                        }
                        ensure!(
                            matches!(leaf.get_kind(), K::IntegerLiteral | K::BoolLiteralExpr),
                            "expected literal initializer"
                        );
                        return Ok(convert(n, self.expression(*value, &[])?));
                    }
                }
                bail!("unsupported reference {}", r.get_name().unwrap_or_default())
            }
            (
                K::UnexposedExpr
                | K::ParenExpr
                | K::CStyleCastExpr
                | K::StaticCastExpr
                | K::FunctionalCastExpr,
                [x],
            ) => {
                ensure!(
                    kind != K::UnexposedExpr || node.get_range() == x.get_range(),
                    "unrecognized conversion"
                );
                Ok(convert(n, read(x)?))
            }
            (K::BinaryOperator, [x, y]) => {
                let lo = x
                    .get_range()
                    .context("missing left operand")?
                    .get_end()
                    .get_file_location()
                    .offset;
                let hi = y
                    .get_range()
                    .context("missing right operand")?
                    .get_start()
                    .get_file_location()
                    .offset;
                let ops: Vec<_> = node
                    .get_range()
                    .context("no operator range")?
                    .tokenize()
                    .into_iter()
                    .filter(|t| (lo..hi).contains(&t.get_location().get_file_location().offset))
                    .collect();
                ensure!(ops.len() == 1, "ambiguous binary operator");
                let op = ops[0].get_spelling();
                let lhs = read(x)?;
                let rhs = match op.as_str() {
                    "&&" => self.under(lhs.clone()).expression(*y, args)?,
                    "||" => self.under(lhs.clone().not_bit()).expression(*y, args)?,
                    _ => read(y)?,
                };
                binary(&op, n, lhs, rhs).map_err(anyhow::Error::msg)
            }
            (K::UnaryOperator, [x]) => {
                let tokens = node.get_range().context("no unary range")?.tokenize();
                let op = tokens
                    .first()
                    .context("empty unary expression")?
                    .get_spelling();
                let a = read(x)?;
                if op == "-" && a.bits == n && word(n) {
                    return Ok(Expr::app(n, &format!("sub{n}"), vec![Expr::lit(n, 0), a]));
                }
                ensure!(
                    matches!(op.as_str(), "!" | "~") && a.bits == n,
                    "unsupported unary operator {op}"
                );
                Ok(Expr::app(n, &format!("inv{n}"), vec![a]))
            }
            (K::ConditionalOperator, [c, x, y]) => {
                let c = read(c)?;
                let x = self.under(c.clone()).expression(*x, args)?;
                let y = self.under(c.clone().not_bit()).expression(*y, args)?;
                ensure!(
                    c.bits == 1 && x.bits == n && y.bits == n,
                    "inconsistent conditional"
                );
                Ok(Expr::app(n, "choose", vec![c, x, y]))
            }
            (K::CallExpr, [callee, ..]) => {
                let mut direct = *callee;
                while direct.get_kind() == K::UnexposedExpr {
                    let [child] = direct.get_children()[..] else {
                        bail!("unrecognized call conversion")
                    };
                    direct = child;
                }
                ensure!(
                    matches!(direct.get_kind(), K::DeclRefExpr | K::MemberRefExpr),
                    "indirect call"
                );
                let def = direct
                    .get_reference()
                    .and_then(|f| f.get_definition())
                    .context("call without a definition")?;
                ensure!(
                    def.is_in_main_file()
                        && matches!(def.get_kind(), K::FunctionDecl | K::Method)
                        && !self.stack.contains(&def)
                        && self.stack.len() < 32,
                    "external, recursive or deep call"
                );
                let object = if direct.get_kind() == K::MemberRefExpr {
                    Some(self.receiver(def, &direct.get_children(), args)?)
                } else {
                    ensure!(
                        def.get_kind() != K::Method || def.is_static_method(),
                        "missing object"
                    );
                    None
                };
                let actuals = node
                    .get_arguments()
                    .context("call arguments")?
                    .iter()
                    .map(|x| self.argument(*x, args))
                    .collect::<Result<Vec<_>>>()?;
                let mut stack = self.stack.clone();
                stack.push(def);
                let inner = Lower {
                    stack,
                    budget: self.budget,
                    inputs: self.inputs,
                    path: self.path.clone(),
                    object,
                };
                let body = inner.lower(def, actuals)?;
                ensure!(body.bits == n, "call result width");
                Ok(body)
            }
            _ => bail!("unsupported expression {kind:?}"),
        }
    }

    fn block(&self, stmts: &[Entity<'a>], mut bindings: Bindings<'a>) -> Result<Expr> {
        for (idx, stmt) in stmts.iter().enumerate() {
            let children = stmt.get_children();
            let tail = &stmts[idx + 1..];
            match stmt.get_kind() {
                K::NullStmt => (),
                K::DeclStmt => {
                    for item in children {
                        ensure!(
                            item.get_kind() == K::VarDecl
                                && matches!(
                                    item.get_storage_class(),
                                    Some(clang::StorageClass::None)
                                        | Some(clang::StorageClass::Auto)
                                ),
                            "expected an automatic local"
                        );
                        let value = self.initialize(item, &bindings)?;
                        bindings.push((item, value));
                    }
                }
                K::ReturnStmt => {
                    ensure!(tail.is_empty(), "statements after return");
                    let [x] = children[..] else {
                        bail!("expected a return value")
                    };
                    return self.expression(x, &bindings);
                }
                K::CompoundStmt if tail.is_empty() => return self.block(&children, bindings),
                K::IfStmt => {
                    let (cond, yes, no) = match children.as_slice() {
                        [c, y] if !tail.is_empty() => (*c, *y, tail),
                        [c, y, n] if tail.is_empty() => (*c, *y, std::slice::from_ref(n)),
                        _ => bail!("expected two terminating branches"),
                    };
                    let c = self.expression(cond, &bindings)?;
                    let yes = self.under(c.clone()).block(&[yes], bindings.clone())?;
                    let no = self.under(c.clone().not_bit()).block(no, bindings)?;
                    ensure!(
                        c.bits == 1 && yes.bits == no.bits,
                        "inconsistent branch types"
                    );
                    return Ok(Expr::app(yes.bits, "choose", vec![c, yes, no]));
                }
                k => bail!("unsupported statement {k:?}"),
            }
        }
        bail!("missing return")
    }

    fn lower(&self, f: Entity<'a>, actuals: Vec<Data>) -> Result<Expr> {
        ensure!(!f.is_variadic(), "variadic function");
        if f.get_kind() == K::Method && !f.is_static_method() {
            let owner = f.get_semantic_parent().context("method without class")?;
            ensure!(
                matches!(
                    owner.get_kind(),
                    K::ClassDecl | K::ClassTemplate | K::StructDecl
                ),
                "union or unnamed class"
            );
            ensure!(
                f.is_const_method()
                    && !f.is_virtual_method()
                    && !f
                        .get_type()
                        .context("missing method type")?
                        .get_display_name()
                        .contains("volatile"),
                "expected a non-virtual, non-volatile const method"
            );
        }
        let args = f.get_arguments().context("missing arguments")?;
        ensure!(args.len() == actuals.len(), "call arity");
        for (a, x) in args.iter().zip(&actuals) {
            x.matches(a.get_type().context("missing parameter type")?)?;
        }
        let block = f
            .get_children()
            .into_iter()
            .find(|x| x.get_kind() == K::CompoundStmt)
            .context("missing body")?;
        let body = self.block(
            &block.get_children(),
            args.into_iter().zip(actuals).collect(),
        )?;
        ensure!(
            body.bits == width(f.get_result_type().context("no return type")?)?,
            "unknown return conversion"
        );
        Ok(body)
    }
}

pub fn analyze(f: Entity) -> Result<Translation> {
    ensure!(
        matches!(f.get_kind(), K::FunctionDecl | K::Method),
        "expected a function or method"
    );
    let mut params = Vec::new();
    let mut actuals = Vec::new();
    let mut domain = Vec::new();
    if f.get_kind() == K::Method && !f.is_static_method() {
        domain.push(
            "this denotes a live object with initialized fields and stable contents".to_string(),
        );
    }
    for p in f.get_arguments().context("missing formal arguments")? {
        if p.get_type()
            .is_some_and(|t| t.get_canonical_type().get_kind() == TypeKind::LValueReference)
        {
            domain.push(format!(
                "{} denotes a live, initialized object with stable contents",
                p.get_name().unwrap_or_default()
            ));
        }
        actuals.push(data::parameter(p, &mut params)?);
        ensure!(params.len() <= 128, "too many arguments");
    }
    let ctx = ContextInputs {
        params,
        projections: RefCell::new(vec![]),
        checks: RefCell::new(vec![]),
    };
    let mut body = Lower {
        stack: vec![f],
        budget: &Cell::new(16384),
        inputs: &ctx,
        path: Expr::lit(1, 1),
        object: Some(Record::Entry("this->".into())),
    }
    .lower(f, actuals)?;

    // Keep the ABI independent of evaluation order. In particular exchanging
    // the operands of a subtraction must not also exchange their meanings.
    let mut inputs = ctx.params;
    let mut obligations = ctx.checks.into_inner();
    let fields = ctx.projections.into_inner();
    if !fields.is_empty() {
        let mut sorted = fields.clone();
        sorted.sort_by(|a, b| a.path.cmp(&b.path));
        let mut renaming = inputs
            .iter()
            .enumerate()
            .map(|(i, p)| Expr::arg(p.bits, i))
            .collect::<Vec<_>>();
        for item in fields {
            let index = sorted
                .iter()
                .position(|p| p.path == item.path)
                .context("missing projection")?;
            renaming.push(Expr::arg(item.bits, inputs.len() + index));
        }
        body = body.substitute(&renaming);
        for o in &mut obligations {
            o.condition = o.condition.substitute(&renaming);
        }
        inputs.extend(sorted);
    }
    ensure!(
        !inputs.is_empty(),
        "expected at least one argument or field read"
    );
    let (file, line, _) = f
        .get_location()
        .context("missing source location")?
        .get_presumed_location();
    let file = if file == "<stdin>" {
        "generated.cpp"
    } else {
        &file
    };
    let code = Function {
        name: f.get_name().context("missing name")?,
        inputs: inputs.iter().map(|p| p.bits).collect(),
        body,
        location: format!("{file}:{line}"),
    };
    Ok(Translation {
        code,
        inputs,
        obligations,
        domain,
    })
}
