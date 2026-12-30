//! Two named C++ actor functions, each invoked once after initialization.
//! Only constant stores and final observations are admitted. One store and
//! one load per location make modification order and reads-from explicit.
use crate::frontend::{Input, Obligation, Translation, admit, names, standard_class};
use anyhow::{Context, Result, bail, ensure};
use clang::{Entity, EntityKind as K, EvaluationResult, TemplateArgument, Type, TypeKind};
use lox::{
    evaluate,
    ir::{Expr, Function, mask},
    order::{Graph, Transfer},
    synchronization,
};
use serde_json::{Value, json};

#[derive(Clone, Copy, PartialEq, Eq, serde::Serialize)]
#[serde(rename_all = "snake_case")]
enum Order {
    Plain,
    Relaxed,
    Release,
    Acquire,
    SeqCst,
}

struct Object<'a> {
    decl: Entity<'a>,
    name: String,
    initial: u64,
    bits: u8,
    atomic: bool,
    store: Option<(usize, u64, Order)>,
    load: Option<(usize, Order)>,
}

enum Output {
    Atomic(usize),
    Message {
        flag: usize,
        data: usize,
        fallback: u64,
    },
}

#[derive(Default)]
struct Program<'a> {
    objects: Vec<Object<'a>>,
    events: Vec<Value>,
}

fn unwrap(mut n: Entity<'_>) -> Result<Entity<'_>> {
    while matches!(n.get_kind(), K::UnexposedExpr | K::ParenExpr) {
        let [child] = n.get_children()[..] else {
            bail!("unexpected conversion")
        };
        ensure!(
            n.get_kind() == K::ParenExpr || n.get_range() == child.get_range(),
            "unsupported actor conversion"
        );
        n = child;
    }
    Ok(n)
}

fn scalar(t: Type) -> Result<u8> {
    let t = t.get_canonical_type();
    ensure!(!t.is_volatile_qualified(), "volatile actor");
    match t.get_kind() {
        TypeKind::Bool => Ok(1),
        TypeKind::UInt if t.get_sizeof() == Ok(4) => Ok(32),
        _ => bail!("expected bool or unsigned in an actor"),
    }
}

fn literal(n: Entity, bits: u8) -> Result<u64> {
    ensure!(
        matches!(
            unwrap(n)?.get_kind(),
            K::IntegerLiteral | K::BoolLiteralExpr
        ),
        "expected a literal value"
    );
    let k = match n.evaluate() {
        Some(EvaluationResult::UnsignedInteger(k)) => k,
        Some(EvaluationResult::SignedInteger(k)) if k >= 0 => k as u64,
        _ => bail!("literal cannot be evaluated"),
    };
    ensure!(k <= mask(bits), "value outside the actor word type");
    Ok(k)
}

fn order(n: Option<&Entity>, load: bool) -> Result<Order> {
    let Some(n) = n else { return Ok(Order::SeqCst) };
    if n.get_kind() == K::UnexposedExpr && n.get_children().is_empty() && n.get_range().is_none() {
        return Ok(Order::SeqCst);
    }
    let decl = unwrap(*n)?
        .get_reference()
        .context("expected a named memory order")?;
    ensure!(
        decl.is_in_system_header()
            && decl
                .get_type()
                .and_then(|t| t.get_canonical_type().get_declaration())
                .is_some_and(|d| standard_class(d, "memory_order")),
        "expected std::memory_order"
    );
    match decl
        .get_name()
        .context("memory order")?
        .trim_start_matches("memory_order_")
    {
        "relaxed" => Ok(Order::Relaxed),
        "seq_cst" => Ok(Order::SeqCst),
        "acquire" if load => Ok(Order::Acquire),
        "release" if !load => Ok(Order::Release),
        x => bail!("unsupported memory order {x}"),
    }
}

impl<'a> Program<'a> {
    fn object(&mut self, source: Entity<'a>, atomic: bool) -> Result<usize> {
        let name = unwrap(source)?;
        ensure!(
            name.get_kind() == K::DeclRefExpr,
            "expected a named shared object"
        );
        let d = name
            .get_reference()
            .and_then(|r| r.get_definition())
            .context("missing shared definition")?;
        admit::shared(d)?;
        ensure!(
            d.get_semantic_parent() == Some(d.get_translation_unit().get_entity()),
            "expected one global shared object"
        );
        if let Some(i) = self.objects.iter().position(|o| o.decl == d) {
            ensure!(
                self.objects[i].atomic == atomic,
                "mixed access to shared object"
            );
            return Ok(i);
        }
        let t = d.get_type().context("shared type")?.get_canonical_type();
        ensure!(!t.is_volatile_qualified(), "volatile shared object");
        let children = d
            .get_children()
            .into_iter()
            .filter(|c| c.is_expression())
            .collect::<Vec<_>>();
        let [init] = children[..] else {
            bail!("shared object needs an explicit initializer")
        };
        let (bits, initial) = if atomic {
            let spec = t.get_declaration().context("atomic class")?;
            ensure!(standard_class(spec, "atomic"), "expected std::atomic");
            let args = spec
                .get_template_arguments()
                .context("atomic specialization")?;
            let [TemplateArgument::Type(ty)] = args[..] else {
                bail!("expected one atomic word")
            };
            let bits = scalar(ty)?;
            let args = init.get_arguments().context("atomic initializer")?;
            let [value] = args[..] else {
                bail!("expected one atomic initializer")
            };
            (bits, literal(value, bits)?)
        } else {
            let bits = scalar(t)?;
            (bits, literal(init, bits)?)
        };
        let label = d.get_name().context("unnamed shared object")?;
        ensure!(
            label.chars().all(|c| c == '_' || c.is_ascii_alphanumeric()),
            "unsupported object name"
        );
        self.objects.push(Object {
            decl: d,
            name: label,
            initial,
            bits,
            atomic,
            store: None,
            load: None,
        });
        Ok(self.objects.len() - 1)
    }

    fn event(&mut self, node: Entity<'a>, actor: &str, store: bool) -> Result<usize> {
        ensure!(self.events.len() < 6, "two-actor limit is six events");
        let node = unwrap(node)?;
        let children = node.get_children();
        let (i, value, ord) = match (node.get_kind(), store, children.as_slice()) {
            (K::BinaryOperator, true, [x, y]) => {
                ensure!(
                    node.get_name().as_deref() == Some("="),
                    "expected one assignment"
                );
                let i = self.object(*x, false)?;
                (i, Some(literal(*y, self.objects[i].bits)?), Order::Plain)
            }
            (K::DeclRefExpr, false, _) => (self.object(node, false)?, None, Order::Plain),
            (K::CallExpr, _, [callee, args @ ..]) => {
                let method = node.get_reference().context("unresolved atomic method")?;
                ensure!(
                    method.get_kind() == K::Method
                        && method.is_in_system_header()
                        && method.get_name().as_deref()
                            == Some(if store { "store" } else { "load" })
                        && callee.get_kind() == K::MemberRefExpr,
                    "expected std::atomic store or load"
                );
                let [base] = callee.get_children()[..] else {
                    bail!("expected one atomic receiver")
                };
                let i = self.object(base, true)?;
                if store {
                    ensure!(matches!(args.len(), 1 | 2), "atomic store arity");
                    (
                        i,
                        Some(literal(args[0], self.objects[i].bits)?),
                        order(args.get(1), false)?,
                    )
                } else {
                    ensure!(args.len() <= 1, "atomic load arity");
                    (i, None, order(args.first(), true)?)
                }
            }
            _ => bail!("unexpected actor event {:?}", node.get_kind()),
        };
        let obj = &mut self.objects[i];
        let id = self.events.len();
        if let Some(v) = value {
            ensure!(
                obj.store.replace((id, v, ord)).is_none(),
                "multiple stores to {}",
                obj.name
            );
        } else {
            ensure!(
                obj.load.replace((id, ord)).is_none(),
                "multiple loads from {}",
                obj.name
            );
        }
        self.events.push(json!({"event":id,"actor":actor,"object":obj.name,"operation":if store{"store"}else{"load"},"order":ord,"value":value}));
        Ok(i)
    }

    fn actor(&mut self, f: Entity<'a>, principal: bool) -> Result<Option<Output>> {
        ensure!(
            f.get_kind() == K::FunctionDecl
                && !f.is_variadic()
                && f.get_arguments().is_some_and(|v| v.is_empty()),
            "actors must be parameterless free functions"
        );
        admit::function(f)?;
        let name = crate::cpp::name(f);
        let typ = f.get_result_type().context("actor result")?;
        let body = f
            .get_children()
            .into_iter()
            .find(|c| c.get_kind() == K::CompoundStmt)
            .context("actor body")?;
        let mut stmts = body.get_children();
        ensure!(!stmts.is_empty(), "empty actor");
        let result = if principal || typ.get_kind() != TypeKind::Void {
            let ret = stmts.pop().context("actor must return a result")?;
            ensure!(
                ret.get_kind() == K::ReturnStmt,
                "expected final observation"
            );
            let [e] = ret.get_children()[..] else {
                bail!("expected one result")
            };
            Some(unwrap(e)?)
        } else {
            None
        };
        for s in stmts {
            self.event(s, &name, true)?;
        }
        let Some(result) = result else {
            return Ok(None);
        };
        let width = scalar(typ)?;
        if result.get_kind() == K::ConditionalOperator {
            ensure!(principal, "only the checked actor may read a plain payload");
            let [flag, yes, no] = result.get_children()[..] else {
                bail!("expected a guarded read")
            };
            let flag = self.event(flag, &name, false)?;
            let data = self.event(yes, &name, false)?;
            ensure!(
                self.objects[flag].atomic
                    && !self.objects[data].atomic
                    && self.objects[data].bits == width,
                "expected an atomic flag guarding one ordinary read"
            );
            Ok(Some(Output::Message {
                flag,
                data,
                fallback: literal(no, width)?,
            }))
        } else {
            let value = self.event(result, &name, false)?;
            ensure!(
                self.objects[value].atomic && self.objects[value].bits == width,
                "expected the value of an atomic load"
            );
            Ok(Some(Output::Atomic(value)))
        }
    }
}

pub fn translate<'a>(root: Entity<'a>, f: Entity<'a>, peer: &str) -> Result<(Translation, Value)> {
    let candidates = crate::outline::functions(root)
        .into_iter()
        .filter(|d| crate::cpp::name(*d) == peer)
        .collect::<Vec<_>>();
    let [other] = candidates[..] else {
        bail!("expected one concurrent partner {peer}")
    };
    ensure!(other != f, "actors must be distinct");
    let mut program = Program::default();
    program.actor(other, false)?;
    let split = program.events.len();
    let output = program.actor(f, true)?.context("missing observation")?;
    let mut used = vec![other, f];
    used.extend(program.objects.iter().map(|o| o.decl));
    names::close(root, used)?;
    let mut inputs = vec![];
    let mut transfers = vec![];
    let mut observed = vec![None; program.objects.len()];
    let mut sc = false;
    let mut weak = false;
    for (i, obj) in program.objects.iter().enumerate() {
        let (store, value, write_order) =
            obj.store.context("each shared location needs one store")?;
        let (load, read_order) = obj.load.context("each shared location needs one load")?;
        if !obj.atomic {
            continue;
        }
        for o in [write_order, read_order] {
            if o == Order::SeqCst {
                sc = true;
            } else {
                weak = true;
            }
        }
        let index = inputs.len();
        inputs.push(Input {
            path: format!("saw_{}", obj.name),
            bits: 1,
            signed: false,
        });
        observed[i] = Some(Expr::branch(
            Expr::arg(1, index),
            Expr::lit(obj.bits, value),
            Expr::lit(obj.bits, obj.initial),
        ));
        transfers.push(Transfer {
            store,
            load,
            release: matches!(write_order, Order::SeqCst | Order::Release),
            acquire: matches!(read_order, Order::SeqCst | Order::Acquire),
        });
    }
    ensure!(
        !inputs.is_empty() && !(sc && weak),
        "expected all sequentially consistent or all non-SC atomic events"
    );
    let graph =
        Graph::new(split, program.events.len(), transfers, sc).context("malformed actor graph")?;
    let symbolic = graph.symbolic();
    let mut obligations = vec![];
    let mut conflict = None;
    let body = match output {
        Output::Atomic(i) => observed[i].clone().context("missing load")?,
        Output::Message {
            flag,
            data,
            fallback,
        } => {
            let condition = lox::integer::cast(1, false, observed[flag].clone().context("flag")?);
            let plain = &program.objects[data];
            let (w, v, _) = plain.store.context("payload store")?;
            let (r, _) = plain.load.context("payload load")?;
            let before = symbolic.before[w][r].clone();
            let after = symbolic.before[r][w].clone();
            let ordered = Expr::app(1, "or1", vec![before.clone(), after]);
            let safe = Expr::branch(
                symbolic.allowed.clone().both(condition.clone()),
                ordered,
                Expr::lit(1, 1),
            );
            obligations.push(Obligation {
                description: format!(
                    "data race on {} between {peer} and {}",
                    plain.name,
                    crate::cpp::name(f)
                ),
                condition: safe,
            });
            conflict = Some((w, r, condition.clone()));
            let payload = Expr::branch(
                before,
                Expr::lit(plain.bits, v),
                Expr::lit(plain.bits, plain.initial),
            );
            Expr::branch(condition, payload, Expr::lit(plain.bits, fallback))
        }
    };
    let mut cases = vec![];
    let mut admitted = 0;
    for k in 0..1u64 << inputs.len() {
        let choices = (0..inputs.len()).map(|i| (k >> i) & 1).collect::<Vec<_>>();
        let (allowed, order) = graph
            .concrete(&choices)
            .context("invalid reads-from assignment")?;
        ensure!(
            evaluate::run(&symbolic.allowed, &choices) == Some(u64::from(allowed)),
            "inconsistent execution graph"
        );
        for (from, row) in symbolic.before.iter().enumerate() {
            for (to, expr) in row.iter().enumerate() {
                ensure!(
                    evaluate::run(expr, &choices) == Some((order[from] >> to) & 1),
                    "inconsistent happens-before edges"
                );
            }
        }
        let race = if let Some((w, r, condition)) = &conflict {
            let occurs = evaluate::run(condition, &choices).context("flag value")? == 1;
            let bad = allowed
                && synchronization::races(
                    occurs,
                    order[*w] & (1 << r) != 0,
                    order[*r] & (1 << w) != 0,
                );
            ensure!(
                evaluate::run(&obligations[0].condition, &choices) == Some(u64::from(!bad)),
                "inconsistent race check"
            );
            bad
        } else {
            false
        };
        if allowed {
            admitted += 1;
        }
        let value = if allowed && !race {
            evaluate::run(&body, &choices)
        } else {
            None
        };
        cases.push(
            json!({"reads_from_store":choices,"admitted":allowed,"race":race,"result":value}),
        );
    }
    ensure!(admitted > 0, "no admissible executions");
    let report = json!({"partner":peer,"model":if sc{"sequentially consistent"}else{"release/acquire and relaxed"},
        "events":program.events,"variables":inputs.iter().map(|p|&p.path).collect::<Vec<_>>(),"allowed":admitted,"cases":cases});
    let code = Function {
        name: f.get_name().context("actor name")?,
        inputs: vec![1; inputs.len()],
        body,
        location: crate::cpp::name(f),
    };
    let domain = vec![
        "one invocation of each actor after the stated initialization, no other accesses".into(),
    ];
    Ok((
        Translation {
            code,
            inputs,
            obligations,
            domain,
            changed: vec![],
            formals: f
                .get_arguments()
                .unwrap_or_default()
                .iter()
                .filter_map(|p| p.get_name())
                .collect(),
            exit: Some(symbolic.allowed),
            output_signed: false,
            output_void: false,
            updates: vec![],
            standard: vec![],
            instances: vec![],
        },
        report,
    ))
}
