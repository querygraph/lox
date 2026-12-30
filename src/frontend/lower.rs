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

/// The integer type that holds an enumeration, or the type itself.
fn holder(t: Type<'_>) -> Type<'_> {
    let t = t.get_canonical_type();
    let base = (t.get_kind() == TypeKind::Enum)
        .then(|| t.get_declaration()?.get_enum_underlying_type())
        .flatten();
    base.map_or(t, |b| b.get_canonical_type())
}

fn signed(t: Type) -> bool {
    matches!(
        holder(t).get_kind(),
        TypeKind::SChar
            | TypeKind::CharS
            | TypeKind::Short
            | TypeKind::Int
            | TypeKind::Long
            | TypeKind::LongLong
    )
}

/// The operands of a comparison. An enumeration can come without the
/// integral promotions, and extending both operands changes no result.
fn promoted(sign: bool, x: Expr) -> Expr {
    if x.bits < 32 { cast(32, sign, x) } else { x }
}

fn width(t: Type) -> Result<u8> {
    let t = t.get_canonical_type();
    ensure!(!t.is_volatile_qualified(), "volatile access");
    if t.get_kind() == TypeKind::Enum {
        // Any other enumeration has only the values its enumerators need.
        ensure!(
            t.get_declaration().is_some_and(admit::fixed),
            "enumeration {} without a fixed underlying type",
            t.get_display_name()
        );
    }
    let t = holder(t);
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

pub mod admit;
mod builtin;
mod constants;
mod data;
mod execute;
mod induction;
mod sequence;
mod size;
mod state;
use data::{Data, Record};
pub use sequence::StandardParam;
pub use sequence::instance;
pub use sequence::standard_class;
pub(super) mod choices;
mod memory;
pub mod names;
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
    /// Names of the parameters, also of those that nothing reads.
    pub formals: Vec<String>,
    /// Parameters by value that the body may change.
    pub changed: Vec<String>,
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
    /// Why the model says nothing about an input that violates this.
    pub fn outside(&self) -> Option<&str> {
        self.description.split_once(OUTSIDE).map(|(_, why)| why)
    }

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

struct ContextInputs<'a> {
    used: RefCell<Vec<Entity<'a>>>,
    params: Vec<Input>,
    projections: RefCell<Vec<Input>>,
    returns: RefCell<state::Returns>,
    constant_depth: Cell<u8>,
    nesting: Cell<usize>,
    checks: RefCell<Vec<Obligation>>,
    plan: Option<induction::Plan<'a>>,
    /// The frame at the head of the loop with an invariant.
    head: RefCell<Option<Bindings<'a>>>,
    /// Where such a function returns.
    exits: RefCell<Vec<Expr>>,
    assumptions: RefCell<std::collections::BTreeSet<String>>,
    instances: RefCell<std::collections::BTreeSet<String>>,
}

impl<'a> ContextInputs<'a> {
    fn note(&self, d: Entity<'a>) {
        let mut used = self.used.borrow_mut();
        if !used.contains(&d) {
            used.push(d);
        }
    }

    fn read(&self, path: String, bits: u8, signed: bool) -> Result<Expr> {
        let mut fields = self.projections.borrow_mut();
        let index = if let Some(i) = fields.iter().position(|f| f.path == path) {
            ensure!(
                fields[i].bits == bits && fields[i].signed == signed,
                "inconsistent types for {path}"
            );
            i
        } else {
            ensure!(fields.len() < 128, Limit("too many record fields"));
            fields.push(Input { path, bits, signed });
            fields.len() - 1
        };
        Ok(Expr::arg(bits, self.params.len() + index))
    }
}

/// A limit of this translation. Unlike code outside of the fragment, it
/// ends the work on the whole function.
#[derive(Debug)]
struct Limit(&'static str);

impl std::fmt::Display for Limit {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str(self.0)
    }
}

impl std::error::Error for Limit {}

/// Every level of the source takes a frame of the host stack.
const NESTING: usize = 400;

/// An input that violates such a condition proves nothing, since the model
/// does not say what the function does with it.
const OUTSIDE: &str = "control must not reach code outside of the model: ";

struct Lower<'a, 's> {
    stack: Vec<Entity<'a>>,
    budget: &'s Cell<usize>,
    inputs: &'s ContextInputs<'a>,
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

    fn nested<T>(&self, step: impl FnOnce() -> Result<T>) -> Result<T> {
        let depth = self.inputs.nesting.get();
        ensure!(depth < NESTING, Limit("the body is nested too deeply"));
        self.inputs.nesting.set(depth + 1);
        let result = step();
        self.inputs.nesting.set(depth);
        result
    }

    /// Forget what a step noted if it fails.
    fn attempt<T>(&self, step: impl FnOnce() -> Result<T>) -> Result<T> {
        let all = self.inputs;
        let (checks, used) = (all.checks.borrow().len(), all.used.borrow().len());
        let exits = all.exits.borrow().len();
        let assumptions = all.assumptions.borrow().clone();
        let instances = all.instances.borrow().clone();
        let result = step();
        if result.is_err() {
            all.checks.borrow_mut().truncate(checks);
            all.used.borrow_mut().truncate(used);
            all.exits.borrow_mut().truncate(exits);
            all.assumptions.replace(assumptions);
            all.instances.replace(instances);
        }
        result
    }

    /// Follow both sides of a test. If one of them has no model, demand that
    /// no input gets there. If neither has one, nor does the whole.
    fn either(
        &self,
        test: &Expr,
        yes: impl FnOnce(&Self) -> Result<Expr>,
        no: impl FnOnce(&Self) -> Result<Expr>,
    ) -> Result<(Expr, Expr)> {
        let left = self.under(test.clone());
        let right = self.under(test.clone().not_bit());
        let leave_out = |side: &Self, e: anyhow::Error, bits| {
            if side.path == self.path {
                return Err(e);
            }
            side.require(Expr::lit(1, 0), &format!("{OUTSIDE}{e:#}"));
            Ok(Expr::lit(bits, 0))
        };
        let a = match left.attempt(|| yes(&left)) {
            Err(e) if e.is::<Limit>() => return Err(e),
            a => a,
        };
        match (a, right.attempt(|| no(&right))) {
            (Ok(a), Ok(b)) => Ok((a, b)),
            (_, Err(e)) if e.is::<Limit>() => Err(e),
            (Err(e), Err(_)) => Err(e),
            (Err(e), Ok(b)) => Ok((leave_out(&left, e, b.bits)?, b)),
            (Ok(a), Err(e)) => {
                let b = leave_out(&right, e, a.bits)?;
                Ok((a, b))
            }
        }
    }

    fn expression(&self, node: Entity<'a>, args: &Bindings<'a>) -> Result<Expr> {
        self.nested(|| self.value(node, args))
    }

    fn value(&self, node: Entity<'a>, args: &Bindings<'a>) -> Result<Expr> {
        let budget = self.budget.get();
        ensure!(budget > 0, Limit("word expression is too large"));
        self.budget.set(budget - 1);
        let kind = node.get_kind();
        let t = node.get_type().context("expression without type")?;
        if kind == K::DeclRefExpr
            && let Some(r) = node.get_reference()
            && let Some((_, value)) = r.get_enum_constant_value()
        {
            let owner = r.get_semantic_parent().context("enumeration")?;
            let base = owner.get_enum_underlying_type();
            self.inputs.note(owner);
            return Ok(Expr::lit(width(base.context("enumeration type")?)?, value));
        }
        if matches!(
            kind,
            K::IntegerLiteral | K::BoolLiteralExpr | K::CharacterLiteral
        ) {
            ensure!(
                kind != K::CharacterLiteral
                    || matches!(t.get_kind(), TypeKind::CharS | TypeKind::CharU),
                "expected one plain character"
            );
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
                self.constant_reference(node, r, n)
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
                admit::conversion(node)?;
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
                let known = |k| move |_: &Self| Ok(Expr::lit(1, k));
                let rhs = match op.as_str() {
                    "&&" => self.either(&lhs, |s| s.expression(*y, args), known(0))?.0,
                    "||" => self.either(&lhs, known(1), |s| s.expression(*y, args))?.1,
                    _ => read(y)?,
                };
                let sign = x.get_type().is_some_and(signed);
                let compared = matches!(op.as_str(), "==" | "!=" | "<" | ">" | "<=" | ">=");
                if compared {
                    let [lhs, rhs] = [lhs, rhs].map(|x| promoted(sign, x));
                    return self.operation(&op, n, lhs, rhs, sign);
                }
                self.operation(&op, n, lhs, rhs, sign)
            }
            (K::UnaryOperator, [x]) => {
                let tokens = node.get_range().context("no unary range")?.tokenize();
                let op = tokens
                    .first()
                    .context("empty unary expression")?
                    .get_spelling();
                if op == "*" {
                    if let Ok(Data::Pointer(object)) = data::lookup(*x, args) {
                        let Data::Scalar(value) = &**object else {
                            bail!("expected a pointer to an integer")
                        };
                        ensure!(value.bits == n, "inconsistent binding");
                        return Ok(value.clone());
                    }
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
                let read = |e: Entity<'a>| move |s: &Self| s.expression(e, args);
                let (x, y) = self.either(&c, read(*x), read(*y))?;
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
                if direct.get_kind() == K::DeclRefExpr {
                    let values = node.get_arguments().context("call arguments")?;
                    if let Some(value) = self.builtin(direct, &values, args)? {
                        ensure!(value.bits == n, "unknown result of a compiler function");
                        return Ok(value);
                    }
                }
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
                let formals = def.get_arguments().context("missing arguments")?;
                let values = node.get_arguments().context("call arguments")?;
                ensure!(formals.len() == values.len(), "call arity");
                let actuals = formals
                    .into_iter()
                    .zip(values)
                    .map(|(p, x)| self.argument(p, x, args))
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
            (K::UnaryExpr, _) => self.size(node, n),
            _ => bail!("unsupported expression {kind:?}"),
        }
    }

    fn void_return(&self) -> bool {
        self.stack
            .last()
            .and_then(|f| f.get_result_type())
            .is_some_and(|t| t.get_canonical_type().get_kind() == TypeKind::Void)
    }

    /// Width of the result. A function without one yields a constant bit.
    fn result_bits(&self) -> Result<u8> {
        if self.void_return() {
            return Ok(1);
        }
        let f = self.stack.last().context("missing function")?;
        width(f.get_result_type().context("no return type")?)
    }

    fn lower(&self, f: Entity<'a>, actuals: Vec<Data>) -> Result<Expr> {
        admit::function(f)?;
        self.inputs.note(f);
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

/// Integer parameters by value that are not only read. No model changes the
/// others. Everything but the conversion
/// of a variable to its value counts as a change.
pub fn changed(f: Entity) -> Vec<String> {
    fn visit<'a>(e: Entity<'a>, value: bool, found: &mut Vec<Entity<'a>>) {
        if !value
            && e.get_kind() == K::DeclRefExpr
            && let Some(d) = e.get_reference()
        {
            found.push(d);
        }
        let read = e.get_kind() == K::UnexposedExpr || value && e.get_kind() == K::ParenExpr;
        for child in e.get_children() {
            visit(child, read, found);
        }
    }
    let mut found = vec![];
    visit(f, false, &mut found);
    let all = f.get_arguments().unwrap_or_default().into_iter();
    let all = all.filter(|p| {
        p.get_type().is_some_and(|t| {
            let t = t.get_canonical_type();
            !t.is_const_qualified() && width(t).is_ok()
        }) && found.contains(p)
    });
    all.filter_map(|p| p.get_name()).collect()
}

pub fn analyze(f: Entity) -> Result<Translation> {
    translate(f, None, false)
}

pub fn inventory(f: Entity) -> Result<Translation> {
    translate(f, None, true)
}

pub fn for_rules(
    clang: &crate::frontend::Reader,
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

fn translate<'a>(
    f: Entity<'a>,
    plan: Option<induction::Plan<'a>>,
    allow_void: bool,
) -> Result<Translation> {
    ensure!(
        matches!(f.get_kind(), K::FunctionDecl | K::Method),
        "expected a function or method"
    );
    super::platform::internal(f)?;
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
    for (i, p) in f
        .get_arguments()
        .context("missing formal arguments")?
        .into_iter()
        .enumerate()
    {
        let place = format!("parameter {}", i + 1);
        let first = params.len();
        if p.get_type()
            .map(|t| t.get_canonical_type().get_kind())
            .is_some_and(|k| matches!(k, TypeKind::LValueReference | TypeKind::Pointer))
        {
            // The body cannot read a parameter without a name.
            let name = p.get_name().filter(|n| !n.is_empty());
            domain.push(format!(
                "{} denotes a live, initialized object with stable contents",
                name.unwrap_or_else(|| place.clone())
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
        for x in params[first..].iter_mut().filter(|x| x.path.is_empty()) {
            x.path.clone_from(&place);
        }
        ensure!(params.len() <= 128, "too many arguments");
    }
    let ctx = ContextInputs {
        used: RefCell::new(vec![]),
        params,
        projections: RefCell::new(vec![]),
        returns: RefCell::new(state::Returns::default()),
        constant_depth: Cell::new(0),
        nesting: Cell::new(0),
        checks: RefCell::new(vec![]),
        plan,
        head: RefCell::new(None),
        exits: RefCell::new(vec![]),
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
    names::close(f.get_translation_unit().get_entity(), ctx.used.into_inner())?;

    // Keep the ABI independent of evaluation order. In particular exchanging
    // the operands of a subtraction must not also exchange their meanings.
    let mut inputs = ctx.params;
    let mut obligations = ctx.checks.into_inner();
    ensure!(
        ctx.plan.is_none() || ctx.head.borrow().is_some(),
        "loop was not visited"
    );
    let exits = ctx.exits.into_inner().into_iter();
    let any = |a, b| Expr::branch(b, Expr::lit(1, 1), a);
    let mut exit = (ctx.plan.is_some()).then(|| exits.reduce(any).unwrap_or(Expr::lit(1, 0)));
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
        changed: changed(f),
        formals: f
            .get_arguments()
            .unwrap_or_default()
            .iter()
            .filter_map(|p| p.get_name())
            .collect(),
        exit,
        output_signed: signed(result),
        output_void,
        updates,
        standard,
        instances: ctx.instances.into_inner().into_iter().collect(),
    })
}
