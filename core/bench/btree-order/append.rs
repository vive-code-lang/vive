use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, BufRead};

struct Key {
    rank: u64,
    payload: Box<u64>,
}

impl PartialEq for Key {
    fn eq(&self, other: &Self) -> bool { self.rank == other.rank }
}
impl Eq for Key {}
impl PartialOrd for Key {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> { Some(self.cmp(other)) }
}
impl Ord for Key {
    fn cmp(&self, other: &Self) -> Ordering { self.rank.cmp(&other.rank) }
}

fn keys(n: u64, side: u64, shape: u64, backwards: bool) -> impl Iterator<Item = Key> {
    (0..n).map(move |i| {
        let i = if backwards { n - 1 - i } else { i };
        let rank = match (side, shape) {
            (0, _) | (_, 0) => 2 * i,
            (_, 1) => 2 * i + 1,
            (_, 2) => 2 * i + 4,
            _ => 4 * i,
        };
        Key { rank, payload: Box::new((side + 1) * 1_000_000 + rank) }
    })
}

fn absorb(h: &mut u64, x: u64) { *h = h.wrapping_mul(33).wrapping_add(x); }

fn observe(set: bool, n: u64, m: u64, shape: u64, backwards: bool, append: bool) -> u64 {
    let mut h = if append { 7 } else { 23 };
    if set {
        let mut left: BTreeSet<_> = keys(n, 0, shape, backwards).collect();
        let mut right: BTreeSet<_> = keys(m, 1, shape, backwards).collect();
        if append { left.append(&mut right); }
        for (i, group) in [left, right].into_iter().enumerate() {
            if i == 1 { absorb(&mut h, 65261); }
            for key in group {
                absorb(&mut h, key.rank);
                absorb(&mut h, *key.payload);
            }
        }
    } else {
        let make = |size, side| keys(size, side, shape, backwards).map(|key| {
            let value = Box::new((side + 3) * 1_000_000 + key.rank);
            (key, value)
        }).collect::<BTreeMap<_, _>>();
        let mut left = make(n, 0);
        let mut right = make(m, 1);
        if append { left.append(&mut right); }
        for (i, group) in [left, right].into_iter().enumerate() {
            if i == 1 { absorb(&mut h, 65261); }
            for (key, val) in group {
                absorb(&mut h, key.rank);
                absorb(&mut h, *key.payload);
                absorb(&mut h, *val);
            }
        }
    }
    h
}

fn main() {
    let set = std::env::args().nth(1).unwrap() == "set";
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let x: Vec<u64> = line.split_whitespace().map(|s| s.parse().unwrap()).collect();
        println!("{} {}", observe(set, x[0], x[1], x[2], x[3] != 0, true),
                 observe(set, x[0], x[1], x[2], x[3] != 0, false));
    }
}
