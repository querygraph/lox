//! Finite memory graphs for two straight-line actors. The symbolic
//! construction emits Word expressions. The independent evaluator uses
//! integer reachability masks and explicitly interleaves the two actors.
use crate::{
    ir::{Expr, Term},
    synchronization::{incoherent, synchronizes},
};

#[derive(Clone, Copy)]
pub struct Transfer {
    pub store: usize,
    pub load: usize,
    pub release: bool,
    pub acquire: bool,
}

pub struct Graph {
    split: usize,
    events: usize,
    channels: Vec<Transfer>,
    sequential: bool,
}

pub struct Symbolic {
    pub before: Vec<Vec<Expr>>,
    pub allowed: Expr,
}

fn either(x: Expr, y: Expr) -> Expr {
    match (&x.term, &y.term) {
        (Term::Const(1), _) | (_, Term::Const(1)) => Expr::lit(1, 1),
        (Term::Const(0), _) => y,
        (_, Term::Const(0)) => x,
        _ if x == y => x,
        _ => Expr::app(1, "or1", vec![x, y]),
    }
}

fn close(edges: &mut [Vec<Expr>]) {
    for k in 0..edges.len() {
        for i in 0..edges.len() {
            if i == k {
                continue;
            }
            for j in 0..edges.len() {
                if j == k {
                    continue;
                }
                let via = edges[i][k].clone().both(edges[k][j].clone());
                edges[i][j] = either(edges[i][j].clone(), via);
            }
        }
    }
}

fn ordered(edges: &[Vec<Expr>]) -> Expr {
    edges
        .iter()
        .enumerate()
        .fold(Expr::lit(1, 1), |ok, (i, row)| {
            ok.both(row[i].clone().not_bit())
        })
}

impl Graph {
    // Two non-empty actors, at most three channels. Every event belongs
    // to at most one channel. Ordinary accesses have no reads-from bit.
    pub fn new(
        split: usize,
        events: usize,
        channels: Vec<Transfer>,
        sequential: bool,
    ) -> Option<Self> {
        if events > 6 || split == 0 || split >= events || channels.is_empty() {
            return None;
        }
        let mut used = [false; 6];
        for t in &channels {
            if sequential && !(t.release && t.acquire) {
                return None;
            }
            for event in [t.store, t.load] {
                if event >= events || used[event] {
                    return None;
                }
                used[event] = true;
            }
        }
        Some(Self {
            split,
            events,
            channels,
            sequential,
        })
    }

    pub fn symbolic(&self) -> Symbolic {
        let mut h = vec![vec![Expr::lit(1, 0); self.events]; self.events];
        for i in 1..self.events {
            if i != self.split {
                h[i - 1][i] = Expr::lit(1, 1);
            }
        }
        for (i, t) in self.channels.iter().enumerate() {
            if t.release && t.acquire {
                h[t.store][t.load] = either(h[t.store][t.load].clone(), Expr::arg(1, i));
            }
        }
        close(&mut h);
        let mut ok = ordered(&h);
        let mut s = h.clone();
        for (i, t) in self.channels.iter().enumerate() {
            let observed = Expr::arg(1, i);
            let (w, r) = (t.store, t.load);
            ok = ok.both(either(h[w][r].clone().not_bit(), observed.clone()));
            ok = ok.both(either(
                h[r][w].clone().not_bit(),
                observed.clone().not_bit(),
            ));
            if self.sequential {
                s[w][r] = either(s[w][r].clone(), observed.clone());
                s[r][w] = either(s[r][w].clone(), observed.not_bit());
            }
        }
        if self.sequential {
            close(&mut s);
            ok = ok.both(ordered(&s));
        }
        Symbolic {
            before: h,
            allowed: ok,
        }
    }

    // Try actual SC schedules. Order within each thread is fixed, so each
    // step can pick just the next event of the first or the second thread.
    fn interleave(&self, a: usize, b: usize, choices: &[u64]) -> bool {
        if a == self.split && b == self.events {
            return true;
        }
        for (i, limit) in [(a, self.split), (b, self.events)] {
            if i >= limit {
                continue;
            }
            let mut possible = true;
            for (k, t) in self.channels.iter().enumerate() {
                if t.load == i {
                    let already = if t.store < self.split {
                        t.store < a
                    } else {
                        t.store < b
                    };
                    if already != (choices[k] == 1) {
                        possible = false;
                    }
                }
            }
            if possible
                && (if i < self.split {
                    self.interleave(a + 1, b, choices)
                } else {
                    self.interleave(a, b + 1, choices)
                })
            {
                return true;
            }
        }
        false
    }

    pub fn concrete(&self, choices: &[u64]) -> Option<(bool, Vec<u64>)> {
        if choices.len() != self.channels.len() || choices.iter().any(|v| *v > 1) {
            return None;
        }
        let mut h = vec![0u64; self.events];
        for (i, v) in h.iter_mut().enumerate() {
            let end = if i < self.split {
                self.split
            } else {
                self.events
            };
            for j in i + 1..end {
                *v |= 1u64 << j;
            }
        }
        for (k, t) in self.channels.iter().enumerate() {
            if synchronizes(t.release, t.acquire, choices[k] != 0) {
                h[t.store] |= 1u64 << t.load;
            }
        }
        for _ in 0..self.events {
            let prev = h.clone();
            for bits in &mut h {
                for (j, extra) in prev.iter().enumerate() {
                    if *bits & (1u64 << j) != 0 {
                        *bits |= *extra;
                    }
                }
            }
            if h == prev {
                break;
            }
        }
        let mut ok = h.iter().enumerate().all(|(i, v)| v & (1u64 << i) == 0);
        for (k, t) in self.channels.iter().enumerate() {
            let sees = choices[k] != 0;
            if incoherent(h[t.store] & (1u64 << t.load) != 0, sees)
                || incoherent(h[t.load] & (1u64 << t.store) != 0, !sees)
            {
                ok = false;
            }
        }
        if self.sequential {
            ok = self.interleave(0, self.split, choices);
        }
        Some((ok, h))
    }
}
