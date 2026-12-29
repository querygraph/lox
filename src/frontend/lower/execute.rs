//! Symbolic execution of an automatic frame. A task stack preserves
//! scope and the distinct destinations of break, continue and return.
//! An unroll limit creates an obligation to prove the loop has exited.
use super::*;
use lox::evaluate;

const LITERAL_LIMIT: u16 = 128;
const SYMBOLIC_LIMIT: u16 = 8;

#[derive(Clone, Copy)]
struct Cycle<'a> {
    test: Entity<'a>,
    step: Option<Entity<'a>>,
    body: Entity<'a>,
    base: usize,
    count: u16,
    symbolic: u16,
}

#[derive(Clone, Copy)]
struct Each<'a> {
    item: Entity<'a>,
    body: Entity<'a>,
    source: usize,
    base: usize,
    index: usize,
}

impl Each<'_> {
    fn element(&self, bindings: &Bindings) -> Result<(Expr, Option<(Expr, bool)>)> {
        let (storage, value) = &bindings[self.source];
        match value {
            Data::Array(xs) => {
                let t = data::canonical(storage.get_type().context("missing range type")?)?;
                let sign = signed(t.get_element_type().context("expected scalar range")?);
                Ok((
                    Expr::lit(1, u64::from(self.index < xs.len())),
                    xs.get(self.index).cloned().map(|x| (x, sign)),
                ))
            }
            Data::Sequence(s) => {
                let more = binary("<", 1, Expr::lit(64, self.index as u64), s.size())
                    .map_err(anyhow::Error::msg)?;
                Ok((more, s.item(self.index)))
            }
            _ => bail!("expected a named array or standard sequence"),
        }
    }
}

#[derive(Clone, Copy)]
enum Task<'a> {
    FinishStep,
    Do(Entity<'a>),
    Leave(usize),
    Test(Cycle<'a>),
    Latch(Cycle<'a>),
    Range(Each<'a>),
    Visit(Each<'a>),
}

pub(super) fn operator(node: Entity, x: Entity, y: Entity) -> Result<String> {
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
    Ok(ops[0].get_spelling())
}

fn constant(x: Expr) -> Expr {
    match evaluate::run(&x, &[]) {
        Some(k) => Expr::lit(x.bits, k),
        None => x,
    }
}

fn schedule<'a>(tasks: &mut Vec<Task<'a>>, c: Cycle<'a>) {
    tasks.push(Task::Latch(c));
    tasks.push(Task::Do(c.body));
}

pub(super) fn check_size(x: &Expr) -> Result<()> {
    let mut work = vec![(x, 0)];
    let mut count = 0;
    while let Some((x, d)) = work.pop() {
        count += 1;
        ensure!(
            d < 160 && count < 16384,
            "symbolic expression exceeds the expansion limit"
        );
        if let lox::ir::Term::App(_, xs) = &x.term {
            work.extend(xs.iter().map(|v| (v, d + 1)));
        }
    }
    Ok(())
}

impl<'a> Lower<'a, '_> {
    fn write(&self, stmt: Entity<'a>, args: &mut Bindings<'a>) -> Result<()> {
        let children = stmt.get_children();
        let (lhs, op, rhs) = match (stmt.get_kind(), children.as_slice()) {
            (K::UnaryOperator, [x]) => {
                let tokens = stmt.get_range().context("missing increment")?.tokenize();
                let text = tokens.iter().map(|t| t.get_spelling()).collect::<Vec<_>>();
                let ends = [text.first(), text.last()];
                let op = ["++", "--"]
                    .into_iter()
                    .find(|op| {
                        text.iter().filter(|t| t.starts_with(op)).count() == 1
                            && ends.into_iter().flatten().any(|t| t == op)
                    })
                    .context("only standalone increment or decrement")?;
                (*x, op[..1].to_string(), Expr::lit(32, 1))
            }
            (K::BinaryOperator | K::CompoundAssignOperator, [x, y]) => {
                let op = operator(stmt, *x, *y)?;
                ensure!(
                    matches!(
                        op.as_str(),
                        "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "^=" | "|=" | "&=" | "<<=" | ">>="
                    ),
                    "expected an assignment"
                );
                (
                    *x,
                    op.trim_end_matches('=').to_string(),
                    self.expression(*y, args)?,
                )
            }
            _ => bail!("unsupported update"),
        };
        let lhs = data::peel(lhs)?;
        let (base, index) = if lhs.get_kind() == K::ArraySubscriptExpr {
            let [b, i] = lhs.get_children()[..] else {
                bail!("unknown subscript")
            };
            (data::peel(b)?, Some(self.expression(i, args)?))
        } else {
            (lhs, None)
        };
        let ty = lhs
            .get_type()
            .context("assignment type")?
            .get_canonical_type();
        ensure!(
            !ty.is_volatile_qualified() && !ty.is_const_qualified(),
            "write to qualified object"
        );
        let update = |old: &Expr| -> Result<Expr> {
            let v = if op.is_empty() {
                ensure!(old.bits == rhs.bits, "unsupported assignment conversion");
                rhs.clone()
            } else {
                let lsign = lhs.get_type().is_some_and(signed);
                let rsign = children
                    .get(1)
                    .is_none_or(|e| e.get_type().is_some_and(signed));
                let (lw, rw) = (old.bits.max(32), rhs.bits.max(32));
                let (ls, rs) = (lsign || old.bits < 32, rsign || rhs.bits < 32);
                let shift = matches!(op.as_str(), "<<" | ">>");
                let w = if shift { lw } else { lw.max(rw) };
                let sign = if shift || lw > rw {
                    ls
                } else if rw > lw {
                    rs
                } else {
                    ls && rs
                };
                let x = cast(w, lsign, old.clone());
                let y = cast(if shift { rw } else { w }, rsign, rhs.clone());
                cast(old.bits, sign, self.operation(&op, w, x, y, sign)?)
            };
            check_size(&v)?;
            Ok(constant(v))
        };
        if index.is_none() && base.get_kind() == K::MemberRefExpr {
            let field = self.field_target(base, args)?;
            *field = update(field)?;
            return Ok(());
        }
        if index.is_none()
            && base.get_kind() == K::CallExpr
            && let Some((xs, i)) = self.sequence_target(base, args)?
        {
            if xs.is_empty() {
                self.require(Expr::lit(1, 0), "cannot write an empty sequence");
                return Ok(());
            }
            let old = self.element(xs, i.clone())?;
            return self.store_items(xs, Some(i), update(&old)?);
        }
        let direct = if base.get_kind() == K::DeclRefExpr {
            let decl = base.get_reference().context("unknown assignment target")?;
            let pos = args
                .iter()
                .rposition(|(k, _)| *k == decl)
                .context("write outside the local frame")?;
            match (&mut args[pos].1, &index) {
                (Data::Scalar(v), None) => {
                    *v = update(v)?;
                    return Ok(());
                }
                (Data::Array(xs), Some(i)) => {
                    let old = self.element(xs, i.clone())?;
                    return self.store_items(xs, index, update(&old)?);
                }
                (Data::Reference(a), None) | (Data::Raw(a), Some(_)) => Some(*a),
                _ => bail!("unsupported assignment target"),
            }
        } else {
            None
        };
        let addr = match direct {
            Some(a) => a,
            None => self.address_of(base, args)?,
        };
        let old = self.read_address(args, addr, index.clone(), width(ty)?)?;
        self.store_address(args, addr, index, update(&old)?)
    }

    pub(super) fn store_items(
        &self,
        xs: &mut [Expr],
        index: Option<Expr>,
        value: Expr,
    ) -> Result<()> {
        if let Some(idx) = index {
            let i = self.index(idx, xs.len())?;
            for (k, x) in xs.iter_mut().enumerate() {
                let eq = constant(
                    binary("==", 1, i.clone(), Expr::lit(i.bits, k as u64))
                        .map_err(anyhow::Error::msg)?,
                );
                *x = Expr::branch(eq, value.clone(), x.clone());
                check_size(x)?;
            }
        } else {
            xs[0] = value;
        }
        Ok(())
    }

    pub(super) fn block(&self, stmts: &[Entity<'a>], bindings: Bindings<'a>) -> Result<Expr> {
        let tasks = stmts.iter().rev().copied().map(Task::Do).collect();
        self.nested(|| self.execute(tasks, bindings, 0))
    }

    fn fork(
        &self,
        c: Expr,
        yes: Vec<Task<'a>>,
        no: Vec<Task<'a>>,
        bindings: Bindings<'a>,
        depth: u16,
    ) -> Result<Expr> {
        ensure!(depth < 80, "too many symbolic branches");
        let (left, right) = (self.under(c.clone()), self.under(c.clone().not_bit()));
        let a = self.nested(|| left.execute(yes, bindings.clone(), depth + 1))?;
        let b = self.nested(|| right.execute(no, bindings, depth + 1))?;
        ensure!(a.bits == b.bits, "inconsistent branch types");
        let result = Expr::branch(c, a, b);
        check_size(&result)?;
        Ok(result)
    }

    // For a guarded scalar assignment only one slot can change. Join it
    // here instead of replicating the entire remaining loop on both arms.
    // The right-hand side's safety checks still belong to the taken arm.
    fn join_assignment(
        &self,
        test: &Expr,
        stmt: Entity<'a>,
        bindings: &mut Bindings<'a>,
    ) -> Result<bool> {
        if stmt.get_kind() != K::BinaryOperator {
            return Ok(false);
        }
        let [lhs, rhs] = stmt.get_children()[..] else {
            return Ok(false);
        };
        if lhs.get_kind() != K::DeclRefExpr || operator(stmt, lhs, rhs)? != "=" {
            return Ok(false);
        }
        let slot = bindings.slot(lhs)?;
        let Data::Scalar(old) = &bindings[slot].1 else {
            return Ok(false);
        };
        let old = old.clone();
        self.under(test.clone()).write(stmt, bindings)?;
        let Data::Scalar(new) = &mut bindings[slot].1 else {
            unreachable!()
        };
        *new = Expr::branch(test.clone(), new.clone(), old);
        check_size(new)?;
        Ok(true)
    }

    fn execute(
        &self,
        mut tasks: Vec<Task<'a>>,
        mut bindings: Bindings<'a>,
        depth: u16,
    ) -> Result<Expr> {
        while let Some(task) = tasks.pop() {
            let budget = self.budget.get();
            ensure!(budget > 0, "execution exceeds the symbolic step budget");
            self.budget.set(budget - 1);
            let stmt = match task {
                Task::FinishStep => {
                    self.end_induction(&bindings)?;
                    return Ok(Expr::lit(1, 1));
                }
                Task::Leave(n) => {
                    self.leave(&mut bindings, n);
                    continue;
                }
                Task::Range(c) => {
                    self.leave(&mut bindings, c.base);
                    let (more, element) = c.element(&bindings)?;
                    if evaluate::run(&more, &[]) == Some(0) {
                        continue;
                    }
                    if element.is_none() {
                        self.require(
                            more.not_bit(),
                            "dynamic sequence read exceeds the observed prefix",
                        );
                        continue;
                    }
                    if evaluate::run(&more, &[]) == Some(1) {
                        tasks.push(Task::Visit(c));
                        continue;
                    }
                    let mut yes = tasks.clone();
                    yes.push(Task::Visit(c));
                    return self.fork(more, yes, tasks, bindings, depth);
                }
                Task::Visit(mut c) => {
                    let (value, sign) = c.element(&bindings)?.1.context("missing range element")?;
                    let bits = width(
                        c.item
                            .get_type()
                            .context("missing iteration variable type")?,
                    )?;
                    bindings.push((c.item, Data::Scalar(cast(bits, sign, value))));
                    c.index += 1;
                    tasks.push(Task::Range(c));
                    tasks.push(Task::Do(c.body));
                    continue;
                }
                Task::Latch(mut c) => {
                    self.leave(&mut bindings, c.base);
                    c.count += 1;
                    tasks.push(Task::Test(c));
                    if let Some(step) = c.step {
                        tasks.push(Task::Do(step));
                    }
                    continue;
                }
                Task::Test(mut c) => {
                    let test = self.expression(c.test, &bindings)?;
                    ensure!(test.bits == 1, "non-Boolean loop test");
                    let v = evaluate::run(&test, &[]);
                    if v == Some(0) {
                        continue;
                    }
                    if c.count >= LITERAL_LIMIT || (v.is_none() && c.symbolic >= SYMBOLIC_LIMIT) {
                        self.require(test.not_bit(), "loop must exit within the unroll limit");
                        continue;
                    }
                    if v.is_some() {
                        schedule(&mut tasks, c);
                        continue;
                    }
                    c.symbolic += 1;
                    let mut yes = tasks.clone();
                    schedule(&mut yes, c);
                    return self.fork(test, yes, tasks, bindings, depth);
                }
                // Clang wraps calls that bind a prvalue argument in a cleanup
                // expression. Only look through a single same-span wrapper.
                Task::Do(s) => data::peel(s)?,
            };
            if self.memory_statement(stmt, &mut bindings)? {
                continue;
            }
            let children = stmt.get_children();
            match stmt.get_kind() {
                K::NullStmt => (),
                K::CallExpr => {
                    let slot = self.standard_update(stmt, &mut bindings)?;
                    ensure!(
                        !tasks
                            .iter()
                            .any(|t| matches!(t,Task::Range(r) if r.source == slot)),
                        "structural change to a vector during iteration"
                    );
                }
                K::DeclStmt => {
                    for item in children {
                        admit::local(item)?;
                        let value = self.initialize(item, &mut bindings)?;
                        if let Data::Scalar(x) = &value {
                            check_size(x)?;
                        }
                        bindings.push((item, value));
                    }
                }
                K::CompoundStmt => {
                    tasks.push(Task::Leave(bindings.len()));
                    tasks.extend(children.into_iter().rev().map(Task::Do));
                }
                K::ReturnStmt => {
                    if self.void_return() && children.is_empty() {
                        self.finish(&mut bindings);
                        return Ok(Expr::lit(1, 1));
                    }
                    let [x] = children[..] else {
                        bail!("expected a return value")
                    };
                    let result = self.expression(x, &bindings)?;
                    check_size(&result)?;
                    self.finish(&mut bindings);
                    return Ok(result);
                }
                K::IfStmt => {
                    let [test, yes, ..] = children[..] else {
                        bail!("expected a condition and a branch")
                    };
                    ensure!(children.len() <= 3, "unsupported if initializer");
                    admit::header(stmt, test, test, yes)?;
                    let test = self.expression(children[0], &bindings)?;
                    ensure!(test.bits == 1, "non-Boolean condition");
                    let known = evaluate::run(&test, &[]);
                    // Joining a loop update avoids exponential unrolling.
                    // Outside loops preserve the branch around the continuation
                    // so AnTT can reduce each arm against a branching spec.
                    if known.is_none()
                        && children.len() == 2
                        && tasks
                            .iter()
                            .any(|t| matches!(t, Task::Range(_) | Task::Latch(_)))
                        && self.join_assignment(&test, children[1], &mut bindings)?
                    {
                        continue;
                    }
                    tasks.push(Task::Leave(bindings.len()));
                    let mut yes = tasks.clone();
                    yes.push(Task::Do(children[1]));
                    if let Some(no) = children.get(2) {
                        tasks.push(Task::Do(*no));
                    }
                    match known {
                        Some(1) => tasks = yes,
                        Some(0) => (),
                        _ => return self.fork(test, yes, tasks, bindings, depth),
                    }
                }
                K::ForRangeStmt => {
                    let [item, range, body] = children[..] else {
                        bail!("expected a range-based for without an initializer statement")
                    };
                    admit::header(stmt, item, range, body)?;
                    admit::local(item)?;
                    ensure!(
                        width(item.get_type().context("missing iteration type")?).is_ok(),
                        "range iteration requires a scalar value, not a reference"
                    );
                    tasks.push(Task::Leave(bindings.len()));
                    let source = if let Some(seq) = self.list_argument(range, &bindings)? {
                        let position = bindings.len();
                        bindings.push((range, Data::Sequence(seq)));
                        position
                    } else {
                        bindings.slot(range)?
                    };
                    tasks.push(Task::Range(Each {
                        item,
                        body,
                        source,
                        base: bindings.len(),
                        index: 0,
                    }));
                }
                K::ForStmt | K::WhileStmt | K::DoStmt => {
                    tasks.push(Task::Leave(bindings.len()));
                    let (test, step, body) = match (stmt.get_kind(), children.as_slice()) {
                        (K::ForStmt, [init, test, step, body]) => {
                            ensure!(init.get_kind() == K::DeclStmt, "expected for variable");
                            admit::header(stmt, *init, *step, *body)?;
                            for item in init.get_children() {
                                admit::local(item)?;
                                let v = self.initialize(item, &mut bindings)?;
                                bindings.push((item, v));
                            }
                            (*test, Some(*step), *body)
                        }
                        (K::WhileStmt, [test, body]) => {
                            admit::header(stmt, *test, *test, *body)?;
                            (*test, None, *body)
                        }
                        (K::DoStmt, [body, test]) => (*test, None, *body),
                        _ => bail!("expected a while, do or complete for loop"),
                    };
                    if self.stack.len() == 1 && self.inputs.plan.is_some() {
                        let (iterate, exit) = self.begin_induction(&mut bindings, test)?;
                        let mut proof = vec![Task::FinishStep];
                        if let Some(step) = step {
                            proof.push(Task::Do(step));
                        }
                        proof.push(Task::Do(body));
                        self.under(iterate)
                            .execute(proof, bindings.clone(), depth)?;
                        return self.under(exit).execute(tasks, bindings, depth);
                    }
                    let c = Cycle {
                        test,
                        step,
                        body,
                        base: bindings.len(),
                        count: 0,
                        symbolic: 0,
                    };
                    if stmt.get_kind() == K::DoStmt {
                        schedule(&mut tasks, c);
                    } else {
                        tasks.push(Task::Test(c));
                    }
                }
                K::BreakStmt | K::ContinueStmt => {
                    let i = tasks
                        .iter()
                        .rposition(|t| matches!(t, Task::Latch(_) | Task::Range(_)))
                        .context("jump outside a loop")?;
                    let base = match tasks[i] {
                        Task::Latch(c) => c.base,
                        Task::Range(c) => c.base,
                        _ => unreachable!(),
                    };
                    self.leave(&mut bindings, base);
                    tasks.truncate(i + usize::from(stmt.get_kind() == K::ContinueStmt));
                }
                K::BinaryOperator | K::CompoundAssignOperator | K::UnaryOperator => {
                    self.write(stmt, &mut bindings)?
                }
                k => bail!("unsupported statement {k:?}"),
            }
        }
        if self.void_return() {
            self.finish(&mut bindings);
            return Ok(Expr::lit(1, 1));
        }
        bail!("missing return")
    }
}
