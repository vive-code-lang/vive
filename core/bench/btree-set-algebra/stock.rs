use std::cmp::Ordering;
use std::collections::BTreeSet;

struct Key { rank: u64, payload: Box<u64> }
impl PartialEq for Key { fn eq(&self, other: &Self) -> bool { self.rank == other.rank } }
impl Eq for Key {}
impl PartialOrd for Key { fn partial_cmp(&self, other: &Self) -> Option<Ordering> { Some(self.cmp(other)) } }
impl Ord for Key { fn cmp(&self, other: &Self) -> Ordering { self.rank.cmp(&other.rank) } }

fn build(n: u64, base: u64, step: u64, side: u64, reverse: bool) -> BTreeSet<Key> {
    let mut out = BTreeSet::new();
    for i in 0..n {
        let index = if reverse { n-1-i } else { i };
        let rank = base.wrapping_add(step.wrapping_mul(index));
        assert!(out.insert(Key { rank, payload: Box::new(rank.wrapping_mul(3).wrapping_add(side)) }));
    }
    out
}

fn mix(h: u64, x: u64) -> u64 { h.wrapping_mul(33).wrapping_add(x) }
fn fold(h: u64, item: &Key) -> u64 { mix(mix(h,item.rank),*item.payload) }

fn observe<'a>(mut iter: impl Iterator<Item=&'a Key>, limit: u64) -> u64 {
    let mut h = 7;
    if limit == 0 { return mix(h,224); }
    let Some(held) = iter.next() else {
        assert!(iter.next().is_none());
        return mix(h,225);
    };
    h = fold(h,held);
    let mut count = 1;
    let mark = loop {
        if count == limit { break 224; }
        let Some(key) = iter.next() else {
            assert!(iter.next().is_none());
            break 225;
        };
        h = fold(h,key);
        count += 1;
    };
    drop(iter);
    fold(mix(h, mark), held)
}

fn lifecycle([n,m,x,y,s,t,op,flags,limit]: [u64;9]) -> u64 {
    let a = build(n,x,s,1,flags&1!=0);
    let b = build(m,y,t,2,flags&2!=0);
    let other = if flags&4==0 { &b } else { &a };
    let result = match op {
        0 => observe(a.union(other), limit),
        1 => observe(a.intersection(other), limit),
        2 => observe(a.difference(other), limit),
        3 => observe(a.symmetric_difference(other), limit),
        4 => 7,
        _ => unreachable!(),
    };
    for key in b { drop(key.payload); }
    for key in a { drop(key.payload); }
    result
}

#[cfg(vive_clock)]
#[no_mangle]
pub extern "C" fn run_set_algebra(n: u64, mode: u64, out: &mut u64) -> bool {
    let (scenario, variant) = (mode/5, mode%5);
    let op = if variant==0 { 4 } else { variant-1 };
    let (mut left, mut right, mut a0, mut b0, mut sa, mut sb, mut limit) =
        (n, n, 0, 1, 2, 2, u64::MAX);
    match scenario {
        0 => (),
        1 => b0=0,
        2 => { right=n.div_ceil(32); b0=2; sb=64; },
        3 => { left=n.div_ceil(32); a0=2; sa=64; b0=0; },
        4 => b0=2*n,
        _ => limit=8,
    }
    *out = lifecycle([left,right,a0,b0,sa,sb,op,1,limit]);
    true
}

#[cfg(not(vive_clock))]
fn main() {
    use std::io::{self, BufRead};
    for line in io::stdin().lock().lines() {
        let v: Vec<u64> = line.unwrap().split_whitespace().map(|x| x.parse().unwrap()).collect();
        println!("{}", lifecycle(v.try_into().unwrap()));
    }
}
