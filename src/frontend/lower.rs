//! Typed C++ to the executable AnTT fragment. All inputs are explicit.
//! In particular a read of a field of the receiver is a projection of
//! an initialized object, not a fresh variable on each use.
use anyhow::{Context, Result, bail, ensure};
use clang::{Entity, EntityKind as K, EvaluationResult as Value, Type, TypeKind};
use lox::{
    integer::{apply, cast},
    ir::{Expr, Function},
    layout::word,
    ops::binary,
};
use std::cell::{Cell, RefCell};

fn signed(t: Type) -> bool {
    matches!(
        t.get_canonical_type().get_kind(),
        TypeKind::SChar
            | TypeKind::CharS
            | TypeKind::Short
            | TypeKind::Int
            | TypeKind::Long
            | TypeKind::LongLong
    )
}

fn width(t: Type) -> Result<u8> {
    let t = t.get_canonical_type();
    ensure!(!t.is_volatile_qualified(), "volatile access");
    match t.get_kind() {
        TypeKind::Bool => Ok(1),
        TypeKind::CharS
        | TypeKind::CharU
        | TypeKind::SChar
        | TypeKind::UChar
        | TypeKind::Short
        | TypeKind::UShort
        | TypeKind::Int
        | TypeKind::Long
        | TypeKind::LongLong
        | TypeKind::UInt
        | TypeKind::ULong
        | TypeKind::ULongLong => {
            let n = (t
                .get_sizeof()
                .map_err(|_| anyhow::anyhow!("incomplete type"))?
                * 8) as u8;
            ensure!(matches!(n, 8 | 16 | 32 | 64), "unsupported width {n}");
            Ok(n)
        }
        _ => bail!("unsupported type {}", t.get_display_name()),
    }
}

mod data;
mod execute;
mod induction;
mod sequence;
mod state;
use data::{Data, Record};
pub use sequence::StandardParam;
pub use sequence::instance;
pub use sequence::standard_class;
mod memory;
use memory::{Address, Bindings};

/// Paths are identities in the C++ source. Two occurrences of the same
/// path must refer to the same entry value, even in an inlined callee.
#[derive(Clone, Debug, serde::Serialize)]
pub struct Input {
    pub path: String,
    pub bits: u8,
    pub signed: bool,
}

pub struct Translation {
    pub code: Function,
    pub inputs: Vec<Input>,
    pub obligations: Vec<Obligation>,
    pub domain: Vec<String>,
    pub exit: Option<Expr>,
    pub output_signed: bool,
    pub output_void: bool,
    /// Entry input slot and final value for every written receiver field.
    pub updates: Vec<(usize, Expr)>,
    pub standard: Vec<StandardParam>,
    pub instances: Vec<String>,
}

#[derive(Clone)]
pub struct Obligation {
    pub description: String,
    pub condition: Expr,
}

impl Obligation {
    /// Keep the depth of the joint goal logarithmic. A loop can generate
    /// thousands of live checks, even when its return value is a literal.
    pub fn conjunction(checks: &[Self]) -> Expr {
        match checks {
            [] => Expr::lit(1, 1),
            [only] => only.condition.clone(),
            _ => {
                let (a, b) = checks.split_at(checks.len() / 2);
                Self::conjunction(a).both(Self::conjunction(b))
            }
        }
    }
}

impl Translation {
    pub fn into_total(self) -> Result<Function> {
        ensure!(
            !self.output_void && self.exit.is_none(),
            "a verification condition is not an executable model"
        );
        ensure!(
            self.updates.is_empty(),
            "receiver writes require a state assessment"
        );
        if let Some(o) = self.obligations.first() {
            bail!("requires a safety proof ({}), use assess", o.description);
        }
        Ok(self.code)
    }
}

struct ContextInputs {
    params: Vec<Input>,
    projections: RefCell<Vec<Input>>,
    returns: RefCell<state::Returns>,
    checks: RefCell<Vec<Obligation>>,
    plan: Option<induction::Plan>,
    head: RefCell<Option<Vec<Expr>>>,
    exit: RefCell<Option<Expr>>,
    assumptions: RefCell<std::collections::BTreeSet<String>>,
    instances: RefCell<std::collections::BTreeSet<String>>,
}

impl ContextInputs {
    fn read(&self, path: String, bits: u8, signed: bool) -> Result<Expr> {
        let mut fields = self.projections.borrow_mut();
        let index = if let Some(i) = fields.iter().position(|f| f.path == path) {
            ensure!(
                fields[i].bits == bits && fields[i].signed == signed,
                "inconsistent types for {path}"
            );
            i
        } else {
            ensure!(fields.len() < 128, "too many record fields");
            fields.push(Input { path, bits, signed });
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

    fn operation(&self, op: &str, n: u8, x: Expr, y: Expr, signed: bool) -> Result<Expr> {
        let result = apply(op, n, x, y, signed).map_err(anyhow::Error::msg)?;
        if let Some(ok) = result.condition {
            let condition = match lox::evaluate::run(&ok, &[]) {
                Some(k) => Expr::lit(1, k),
                None => ok,
            };
            self.require(condition, result.reason);
        }
        Ok(result.value)
    }

    fn expression(&self, node: Entity<'a>, args: &Bindings<'a>) -> Result<Expr> {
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
        if matches!(
            kind,
            K::IntegerLiteral | K::BoolLiteralExpr | K::CharacterLiteral
        ) {
            let value = match node.evaluate() {
                Some(Value::UnsignedInteger(x)) => x,
                Some(Value::SignedInteger(x)) => x as u64,
                _ => bail!("invalid literal"),
            };
            let bits = if kind == K::BoolLiteralExpr {
                1
            } else {
                (t.get_sizeof().unwrap_or(0) * 8) as u8
            };
            ensure!(
                matches!(bits, 1 | 8 | 16 | 32 | 64),
                "unsupported literal width"
            );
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
                if let Data::Raw(addr) = data::lookup(*array, args)? {
                    return self.read_address(args, *addr, Some(read(index)?), n);
                }
                let Data::Array(xs) = data::lookup(*array, args)? else {
                    bail!("expected an array with known bound")
                };
                ensure!(xs[0].bits == n, "element type mismatch");
                self.element(xs, read(index)?)
            }
            (K::DeclRefExpr, [literal])
                if node.get_reference().is_none()
                    && self
                        .stack
                        .last()
                        .is_some_and(|d| d.get_template().is_some())
                    && matches!(literal.get_kind(), K::IntegerLiteral | K::BoolLiteralExpr) =>
            {
                let v = match node.evaluate() {
                    Some(Value::UnsignedInteger(k)) => k,
                    Some(Value::SignedInteger(k)) => k as u64,
                    _ => bail!("non-integral template argument"),
                };
                Ok(Expr::lit(n, v))
            }
            (K::DeclRefExpr, _) => {
                let r = node.get_reference().context("unresolved reference")?;
                if let Some((_, Data::Reference(a))) = args.iter().rev().find(|(a, _)| *a == r) {
                    return self.read_address(args, *a, None, n);
                }
                if let Some((_, Data::Scalar(x))) = args.iter().rev().find(|(a, _)| *a == r) {
                    ensure!(x.bits == n, "inconsistent binding");
                    return Ok(x.clone());
                }
                if r.get_kind() == K::VarDecl
                    && t.get_canonical_type().is_const_qualified()
                    && r.get_semantic_parent().is_some_and(|p| {
                        p == r.get_translation_unit().get_entity()
                            || p.get_kind() == K::Namespace
                            || matches!(p.get_kind(), K::StructDecl | K::ClassDecl)
                                && r.get_storage_class() == Some(clang::StorageClass::Static)
                    })
                {
                    let init: Vec<_> = r
                        .get_children()
                        .into_iter()
                        .filter(|e| e.get_kind() != K::TypeRef)
                        .collect();
                    if let [value] = init.as_slice() {
                        // Only literal arithmetic, checked against Clang's value
                        // at the use site. Never follow globals transitively or
                        // turn a dynamic initializer into a pure input.
                        let mut pending = vec![*value];
                        while let Some(x) = pending.pop() {
                            ensure!(
                                matches!(
                                    x.get_kind(),
                                    K::IntegerLiteral
                                        | K::BoolLiteralExpr
                                        | K::CharacterLiteral
                                        | K::ParenExpr
                                        | K::TypeRef
                                        | K::UnexposedExpr
                                        | K::CStyleCastExpr
                                        | K::StaticCastExpr
                                        | K::FunctionalCastExpr
                                        | K::BinaryOperator
                                        | K::UnaryOperator
                                        | K::ConditionalOperator
                                ),
                                "expected constant arithmetic over literals"
                            );
                            pending.extend(x.get_children());
                        }
                        let guard_count = self.inputs.checks.borrow().len();
                        let expr = cast(
                            n,
                            value.get_type().is_some_and(signed),
                            self.expression(*value, &Bindings::default())?,
                        );
                        let literal = match node.evaluate() {
                            Some(Value::UnsignedInteger(k)) => k,
                            Some(Value::SignedInteger(k)) => k as u64,
                            _ => bail!("constant initializer was not evaluated"),
                        };
                        let value = Expr::lit(n, literal);
                        ensure!(
                            guard_count == self.inputs.checks.borrow().len()
                                && lox::evaluate::run(&expr, &[])
                                    == lox::evaluate::run(&value, &[]),
                            "constant initializer failed its independent check"
                        );
                        return Ok(value);
                    }
                }
                bail!("unsupported reference {}", r.get_name().unwrap_or_default())
            }
            (
                K::UnexposedExpr
                | K::ParenExpr
                | K::CStyleCastExpr
                | K::StaticCastExpr
                | K::InitListExpr
                | K::FunctionalCastExpr,
                [x],
            ) => {
                ensure!(
                    kind != K::UnexposedExpr || node.get_range() == x.get_range(),
                    "unrecognized conversion"
                );
                if n == 1
                    && x.get_type()
                        .is_some_and(|t| t.get_canonical_type().get_kind() == TypeKind::Pointer)
                {
                    let addr = self.pointer(*x, args)?;
                    return Ok(Expr::lit(1, u64::from(addr != Address::Null)));
                }
                Ok(cast(n, x.get_type().is_some_and(signed), read(x)?))
            }
            (K::InitListExpr, []) => Ok(Expr::lit(n, 0)),
            (K::BinaryOperator, [x, y]) => {
                let op = execute::operator(node, *x, *y)?;
                if matches!(op.as_str(), "==" | "!=")
                    && x.get_type()
                        .is_some_and(|t| t.get_canonical_type().get_kind() == TypeKind::Pointer)
                {
                    let x = self.pointer(*x, args)?;
                    let y = self.pointer(*y, args)?;
                    ensure!(
                        x == Address::Null || y == Address::Null,
                        "only null comparisons on pointers"
                    );
                    return Ok(Expr::lit(1, u64::from((x == y) == (op == "=="))));
                }
                let lhs = read(x)?;
                let rhs = match op.as_str() {
                    "&&" => self.under(lhs.clone()).expression(*y, args)?,
                    "||" => self.under(lhs.clone().not_bit()).expression(*y, args)?,
                    _ => read(y)?,
                };
                self.operation(&op, n, lhs, rhs, x.get_type().is_some_and(signed))
            }
            (K::UnaryOperator, [x]) => {
                let tokens = node.get_range().context("no unary range")?.tokenize();
                let op = tokens
                    .first()
                    .context("empty unary expression")?
                    .get_spelling();
                if op == "*" {
                    let addr = self.pointer(*x, args)?;
                    return self.read_address(args, addr, None, n);
                }
                let a = read(x)?;
                if op == "-" && a.bits == n && word(n) {
                    return self.operation("-", n, Expr::lit(n, 0), a, signed(t));
                }
                if op == "+" && a.bits == n {
                    return Ok(a);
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
                if let Some(value) = self.unique_read(node, args, n)? {
                    return Ok(value);
                }
                if let Some(value) = self.standard_read(node, args, n)? {
                    return Ok(value);
                }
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
                if def.get_template().is_some() {
                    let label = sequence::instance(def)?;
                    self.inputs.instances.borrow_mut().insert(label);
                }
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

    fn void_return(&self) -> bool {
        self.stack
            .last()
            .and_then(|f| f.get_result_type())
            .is_some_and(|t| t.get_canonical_type().get_kind() == TypeKind::Void)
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
                (f.is_const_method() || self.stack.len() == 1)
                    && !f.is_virtual_method()
                    && !f
                        .get_type()
                        .context("missing method type")?
                        .get_display_name()
                        .contains("volatile"),
                "expected a non-virtual, non-volatile method and const helpers"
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
            self.void_return()
                || body.bits == width(f.get_result_type().context("no return type")?)?,
            "unknown return conversion"
        );
        Ok(body)
    }
}

pub fn analyze(f: Entity) -> Result<Translation> {
    translate(f, None, false)
}

pub fn inventory(f: Entity) -> Result<Translation> {
    translate(f, None, true)
}

pub fn for_rules(
    clang: &clang::Clang,
    f: Entity,
    rules: &[String],
    inventory: bool,
) -> Result<Translation> {
    translate(
        f,
        induction::plan(clang, f, rules)?,
        inventory
            || rules
                .iter()
                .any(|r| r == "safe" || state::writable(f) && r.starts_with("ensures ")),
    )
}

fn translate(f: Entity, plan: Option<induction::Plan>, allow_void: bool) -> Result<Translation> {
    ensure!(
        matches!(f.get_kind(), K::FunctionDecl | K::Method),
        "expected a function or method"
    );
    let result = f.get_result_type().context("missing result type")?;
    let output_void = result.get_canonical_type().get_kind() == TypeKind::Void;
    ensure!(
        !output_void || allow_void,
        "void functions require safety or a receiver postcondition"
    );
    let mut params = Vec::new();
    let mut actuals = Vec::new();
    let mut domain = Vec::new();
    if state::writable(f) {
        state::check_formals(f)?;
        domain.push(
            "this denotes a live object with initialized fields and exclusive access for the call"
                .into(),
        );
    } else if state::is_instance(f) {
        domain.push(
            "this denotes a live object with initialized fields and stable contents".to_string(),
        );
    }
    let mut standard = vec![];
    for p in f.get_arguments().context("missing formal arguments")? {
        if p.get_type()
            .is_some_and(|t| t.get_canonical_type().get_kind() == TypeKind::LValueReference)
        {
            domain.push(format!(
                "{} denotes a live, initialized object with stable contents",
                p.get_name().unwrap_or_default()
            ));
        }
        if let Some((seq, formal)) = sequence::parameter(p, &mut params)? {
            if seq.view() {
                domain.push(format!(
                    "{} views initialized storage that stays live throughout the call",
                    formal.name
                ));
            }
            standard.push(formal);
            actuals.push(Data::Sequence(seq));
        } else {
            actuals.push(data::parameter(p, &mut params)?);
        }
        ensure!(params.len() <= 128, "too many arguments");
    }
    let ctx = ContextInputs {
        params,
        projections: RefCell::new(vec![]),
        returns: RefCell::new(state::Returns::default()),
        checks: RefCell::new(vec![]),
        plan,
        head: RefCell::new(None),
        exit: RefCell::new(None),
        assumptions: RefCell::new(Default::default()),
        instances: RefCell::new(Default::default()),
    };
    let mut body = Lower {
        stack: vec![f],
        budget: &Cell::new(16384),
        inputs: &ctx,
        path: Expr::lit(1, 1),
        object: Some(Record::Entry("this->".into(), state::Fields::new())),
    }
    .lower(f, actuals)?;

    // Keep the ABI independent of evaluation order. In particular exchanging
    // the operands of a subtraction must not also exchange their meanings.
    let mut inputs = ctx.params;
    let mut obligations = ctx.checks.into_inner();
    let mut exit = ctx.exit.into_inner();
    ensure!(exit.is_some() == ctx.plan.is_some(), "loop was not visited");
    let mut updates = vec![];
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
        exit = exit.map(|x| x.substitute(&renaming));
        for o in &mut obligations {
            o.condition = o.condition.substitute(&renaming);
        }
        inputs.extend(sorted);
        updates = ctx.returns.into_inner().finalize(&inputs, &renaming)?;
    }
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
    domain.extend(ctx.assumptions.into_inner());
    Ok(Translation {
        code,
        inputs,
        obligations,
        domain,
        exit,
        output_signed: signed(result),
        output_void,
        updates,
        standard,
        instances: ctx.instances.into_inner().into_iter().collect(),
    })
}
