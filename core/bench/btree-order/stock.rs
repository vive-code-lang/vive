use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, BufRead};

struct Scheduled {
    rank: u64,
    payload: Box<u64>,
}

impl Scheduled {
    fn new(rank: u64, base: u64) -> Self {
        Self { rank, payload: Box::new(rank.wrapping_add(base)) }
    }

    fn finish(self, h: &mut u64) {
        fold(h, self.rank);
        fold(h, *self.payload);
    }
}

impl PartialEq for Scheduled {
    fn eq(&self, other: &Self) -> bool { self.rank == other.rank }
}
impl Eq for Scheduled {}
impl PartialOrd for Scheduled {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> { Some(self.cmp(other)) }
}
impl Ord for Scheduled {
    fn cmp(&self, other: &Self) -> Ordering { self.rank.cmp(&other.rank) }
}

fn fold(h: &mut u64, x: u64) { *h = h.wrapping_mul(33).wrapping_add(x); }

fn set(n: u64, query: u64) -> u64 {
    let mut tree = BTreeSet::new();
    let mut h = 7;
    for i in (0..n).rev() { assert!(tree.insert(Scheduled::new(i, 100))); }
    let extra = Scheduled::new(query, 1000);
    if tree.contains(&extra) { extra.finish(&mut h); } else { assert!(tree.insert(extra)); }
    let query = Scheduled::new(query, 9000);
    fold(&mut h, *tree.get(&query).unwrap().payload);
    query.finish(&mut h);
    for item in tree { item.finish(&mut h); }
    h
}

fn map(n: u64, query: u64) -> u64 {
    let mut tree = BTreeMap::new();
    let mut h = 7;
    for i in (0..n).rev() {
        assert!(tree.insert(Scheduled::new(i, 100), i + 10000).is_none());
    }
    let query = Scheduled::new(query, 9000);
    if let Some((resident, _)) = tree.get_key_value(&query) {
        fold(&mut h, *resident.payload);
        let (key, value) = tree.remove_entry(&query).unwrap();
        key.finish(&mut h);
        fold(&mut h, value);
    }
    query.finish(&mut h);
    while let Some((key, value)) = tree.pop_first() {
        key.finish(&mut h);
        fold(&mut h, value);
    }
    h
}

fn main() {
    let is_map = std::env::args().nth(1).unwrap() == "map";
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut fields = line.split_whitespace().map(|x| x.parse().unwrap());
        let n = fields.next().unwrap();
        let q = fields.next().unwrap();
        println!("{}", if is_map { map(n,q) } else { set(n,q) });
    }
}
