use std::collections::BTreeSet;
use std::io::{self, BufRead};

fn build(n: u64, base: u64, step: u64, reverse: bool, shrink: bool) -> BTreeSet<u64> {
    let key = |i: u64| base.wrapping_add(i.wrapping_mul(step));
    let mut set = BTreeSet::new();
    for i in 0..n {
        set.insert(key(if reverse { n - 1 - i } else { i }));
    }
    if shrink {
        for i in 0..n.saturating_sub(2) {
            assert!(set.remove(&key(i)));
        }
    }
    set
}

fn ends(mut h: u64, set: &BTreeSet<u64>) -> u64 {
    h = h.wrapping_mul(33);
    if let Some(first) = set.first() {
        h = h.wrapping_add(1).wrapping_mul(33).wrapping_add(*first);
        h = h.wrapping_mul(33).wrapping_add(*set.last().unwrap());
    }
    h
}

fn main() {
    for line in io::stdin().lock().lines() {
        let v: Vec<u64> = line.unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        let (a, b) = (build(v[0], v[2], v[4], v[6] & 1 != 0, v[6] & 4 != 0),
                      build(v[1], v[3], v[5], v[6] & 2 != 0, v[6] & 8 != 0));
        let answer = match v[7] {
            0 => 7,
            1 => ends(ends(7, &a), &b),
            2 => a.is_subset(&b) as u64,
            3 => a.is_superset(&b) as u64,
            4 => a.is_disjoint(&b) as u64,
            5 => a.is_subset(&a) as u64,
            6 => a.is_disjoint(&a) as u64,
            7 => (a.len() as u64 * 33 + b.len() as u64) * 2 + a.is_empty() as u64,
            _ => unreachable!(),
        };
        println!("{}", answer);
    }
}
