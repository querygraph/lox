//! Compare reachability predicates with an independent explicit enumeration.
//! Event positions are permuted within each split. Canonical channel numbering
//! removes only renamings of locations.
use lox::{
    evaluate,
    order::{Graph, Transfer},
};

fn check(events: usize, transfers: &[Transfer]) -> usize {
    let n = transfers.len();
    let mut tested = 0;
    for split in 1..events {
        let orders = 1 << (n * 2);
        for order in 0..=orders {
            let sc = order == orders;
            let mut channels = transfers.to_vec();
            for (i, t) in channels.iter_mut().enumerate() {
                t.release = sc || order & (1 << (i * 2)) != 0;
                t.acquire = sc || order & (2 << (i * 2)) != 0;
            }
            let g = Graph::new(split, events, channels, sc).unwrap();
            let expr = g.symbolic();
            for assignment in 0..1u64 << n {
                let bits = (0..n).map(|i| (assignment >> i) & 1).collect::<Vec<_>>();
                let (ok, before) = g.concrete(&bits).unwrap();
                assert_eq!(evaluate::run(&expr.allowed, &bits), Some(u64::from(ok)));
                for (row, edges) in expr.before.iter().zip(&before) {
                    for (i, edge) in row.iter().enumerate() {
                        assert_eq!(evaluate::run(edge, &bits), Some((edges >> i) & 1));
                    }
                }
                tested += 1;
            }
        }
    }
    tested
}

fn positions(events: usize, used: u8, channels: &mut Vec<Transfer>) -> usize {
    if channels.len() * 2 == events {
        return check(events, channels);
    }
    let mut n = 0;
    for store in channels.last().map_or(0, |t| t.store + 1)..events {
        for load in 0..events {
            let here = (1 << store) | (1 << load);
            if store == load || used & here != 0 {
                continue;
            }
            channels.push(Transfer {
                store,
                load,
                release: false,
                acquire: false,
            });
            n += positions(events, used | here, channels);
            channels.pop();
        }
    }
    n
}

#[test]
fn all_assignments_on_one_to_three_atomic_locations() {
    assert_eq!(positions(2, 0, &mut vec![]), 2 * 5 * 2);
    assert_eq!(positions(4, 0, &mut vec![]), 12 * 3 * 17 * 4);
    assert_eq!(positions(6, 0, &mut vec![]), 120 * 5 * 65 * 8);
}

#[test]
fn invalid_inputs_are_rejected_before_constructing_edges() {
    let t = Transfer {
        store: 0,
        load: 1,
        release: true,
        acquire: false,
    };
    for (split, events) in [(0, 2), (1, 1), (2, 2), (1, 7)] {
        assert!(Graph::new(split, events, vec![t], false).is_none());
    }
    assert!(Graph::new(1, 2, vec![t], true).is_none());
    assert!(Graph::new(1, 2, vec![], true).is_none());
    assert!(Graph::new(2, 4, vec![t, t], false).is_none());
    assert!(Graph::new(1, 2, vec![Transfer { load: 2, ..t }], false).is_none());
    let graph = Graph::new(1, 2, vec![t], false).unwrap();
    for invalid in [vec![], vec![0, 1], vec![2]] {
        assert!(graph.concrete(&invalid).is_none());
    }
}
