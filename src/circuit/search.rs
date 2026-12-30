//! Search for a short proof. The kernels check whatever comes out of it, so
//! nothing here needs to be trusted. The size of a diagram depends on the
//! order in which it reads the inputs, often by orders of magnitude.
use super::*;

/// Bindings in a proof. The kernels need time for each of them.
pub(super) const BUDGET: usize = 48_000;
/// A proof of this length is not worth a search for a shorter one.
const SHORT: usize = 4_000;

/// What the caller knows about the arguments of a claim.
#[derive(Default)]
pub struct Hints {
    /// An argument of a lower rank selects among others, as an index or a
    /// shift count does. A diagram that reads it last has to remember all
    /// the others.
    pub ranks: Vec<u8>,
    /// Arguments whose bits meet in operations on words.
    pub groups: Vec<Vec<usize>>,
}

/// What the proofs of all parts have in common.
pub(super) struct Search {
    pub(super) nargs: usize,
    pub(super) orders: Vec<Order>,
    pub(super) groups: Vec<Vec<usize>>,
    /// Gates that are already defined around the current part.
    pub(super) named: HashSet<Id>,
}

impl Order {
    /// The same order, except that a group comes before or after all others.
    fn moved(&self, group: &[usize], nargs: usize, front: bool, high: bool) -> Self {
        let mut ranks = self.ranks.clone();
        ranks.resize(nargs, 0);
        let mut places = ranks.clone();
        places.sort_unstable();
        places.dedup();
        let place = |r: u8| 1 + places.iter().position(|p| *p == r).unwrap_or(0) as u8;
        ranks = ranks.into_iter().map(place).collect();
        for a in group {
            ranks[*a] = if front { 0 } else { u8::MAX };
        }
        Self { high, ranks }
    }
}

impl Circuit {
    /// Produce a proof term of `Same goal on`, or exhibit a falsifying input.
    pub fn certify(&mut self, root: Id, nargs: usize, hints: &Hints) -> Result<Certificate> {
        let order = |ranks: &[u8]| {
            [true, false].map(|high| Order {
                high,
                ranks: ranks.to_vec(),
            })
        };
        let mut orders = order(&[]).to_vec();
        if hints.ranks.iter().any(|r| *r != hints.ranks[0]) {
            orders.extend(order(&hints.ranks));
        }
        let mut search = Search {
            nargs,
            orders,
            groups: hints.groups.clone(),
            named: HashSet::new(),
        };
        // Most claims are small enough for one diagram in a simple order.
        let whole = self.choose(root, &search, BUDGET, false);
        let mut limit = BUDGET;
        if let Some(best) = &whole {
            if best.size <= SHORT || !best.holds {
                return self.certify_order(root, &search, BUDGET, &best.order);
            }
            limit = best.size - 1;
        }
        if let Ok(proof) = self.in_parts(root, &mut search, limit) {
            return Ok(proof);
        }
        search.named.clear();
        match whole {
            Some(best) => self.certify_order(root, &search, BUDGET, &best.order),
            None => self.shortest(root, &search, BUDGET),
        }
    }

    /// The parts of a conjunction can do with smaller diagrams, each in an
    /// order of its own. They share the definitions of the gates.
    pub(super) fn in_parts(
        &mut self,
        root: Id,
        search: &mut Search,
        limit: usize,
    ) -> Result<Certificate> {
        let mut script = String::new();
        self.define(root, search, &mut script)?;
        search.named.extend(self.reachable(root));
        let mut proof = self.parts(ON, root, search, limit)?;
        proof.answer = proof.answer.map(|term| script + &term);
        Ok(proof)
    }

    /// Prove that a guard implies a goal, one conjunct at a time.
    fn parts(
        &mut self,
        guard: Id,
        goal: Id,
        search: &mut Search,
        limit: usize,
    ) -> Result<Certificate> {
        match self.operands(goal) {
            Some([b, OFF, a]) => {
                let first = self.parts(guard, a, search, limit)?;
                let Ok(p) = first.answer else {
                    return Ok(first);
                };
                let second = self.parts(guard, b, search, limit - first.size)?;
                let [g, x, y] = [guard, a, b].map(|i| self.name(i));
                Ok(Certificate {
                    size: first.size + second.size,
                    nodes: first.nodes + second.nodes,
                    steps: first.steps + second.steps,
                    answer: (second.answer).map(|q| format!("  both {g} {x} {y} (\n{p}) (\n{q})")),
                })
            }
            Some([path, ON, body]) if guard == ON && self.splits(body) => {
                self.parts(path, body, search, limit)
            }
            Some([path, ON, body]) if self.splits(body) => {
                let joint = self.and(guard, path);
                let new = search.named.insert(joint);
                let mut proof = self.parts(joint, body, search, limit)?;
                if new {
                    search.named.remove(&joint);
                }
                let [g, p, y, both] = [guard, path, body, joint].map(|i| self.name(i));
                proof.answer = proof.answer.map(|q| {
                    format!("  let {both} = sel {p} off {g} in\n  curry {g} {p} {y} (\n{q})")
                });
                Ok(proof)
            }
            _ => {
                let root = self.sel(guard, ON, goal);
                self.shortest(root, search, limit)
            }
        }
    }

    /// Is there a conjunction behind the conditions of this goal?
    fn splits(&self, mut goal: Id) -> bool {
        while let Some([_, ON, body]) = self.operands(goal) {
            goal = body;
        }
        matches!(self.operands(goal), Some([_, OFF, _]))
    }

    /// Prove a goal in one piece.
    fn shortest(&self, root: Id, search: &Search, limit: usize) -> Result<Certificate> {
        if let Some(best) = self.choose(root, search, limit, true) {
            return self.certify_order(root, search, limit, &best.order);
        }
        let mut fixed = search.orders[..2]
            .iter()
            .filter_map(|order| self.certify_fixed(root, search, limit, order).ok());
        fixed
            .next()
            .context("the decision diagram exceeded the proof budget")
    }

    /// Measure the simple orders. If that is not enough, move the groups.
    fn choose(&self, root: Id, search: &Search, limit: usize, moves: bool) -> Option<Attempt> {
        let mut best = None::<Attempt>;
        // Is it time to stop?
        let consider = |best: &mut Option<Attempt>, order: Order| {
            let limit = best.as_ref().map_or(limit, |b| b.size - 1);
            if let Some(next) = self.measure(root, limit, order) {
                *best = Some(next);
            }
            best.as_ref().is_some_and(|b| b.size <= 250 || !b.holds)
        };
        for (i, order) in search.orders.iter().enumerate() {
            if i == 2 && best.as_ref().is_some_and(|b| b.size <= SHORT) {
                break;
            }
            if consider(&mut best, order.clone()) {
                return best;
            }
        }
        for _ in 0..3 {
            if !moves || search.groups.len() < 2 || best.as_ref().is_some_and(|b| b.size <= SHORT) {
                break;
            }
            let start = best
                .as_ref()
                .map_or(&search.orders[0], |b| &b.order)
                .clone();
            let before = best.as_ref().map(|b| b.size);
            for group in &search.groups {
                for (front, high) in [(true, true), (true, false), (false, true), (false, false)] {
                    let order = start.moved(group, search.nargs, front, high);
                    if consider(&mut best, order) {
                        return best;
                    }
                }
            }
            if best.as_ref().map(|b| b.size) == before {
                break;
            }
        }
        best
    }

    /// Build a diagram without its proof.
    fn measure(&self, root: Id, limit: usize, order: Order) -> Option<Attempt> {
        let mut out = Diagram {
            order,
            limit,
            silent: true,
            ..Diagram::default()
        };
        let result = self.emit(root, &mut out, "", &Fixed::new()).ok()?;
        Some(Attempt {
            size: out.bindings,
            holds: result == ON,
            order: out.order,
        })
    }
}

struct Attempt {
    size: usize,
    holds: bool,
    order: Order,
}
