use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, BufRead};

fn observe<T>(
    mut iter: impl DoubleEndedIterator<Item = T> + ExactSizeIterator,
    mask: u64, limit: u64, retry: bool, fold: impl Fn(u64, T) -> u64,
) -> u64 {
    let mut h = 7u64;
    let mut i = 0;
    loop {
        let left = iter.len();
        h = h.wrapping_mul(33).wrapping_add(left as u64);
        if left == 0 {
            assert!(iter.next().is_none() && iter.next_back().is_none());
            return h;
        }
        if i == limit {
            h = h.wrapping_mul(33).wrapping_add(17);
            if !retry { return h; }
        }
        let item = if mask.rotate_right(i as u32) & 1 != 0 { iter.next_back() } else { iter.next() };
        h = fold(h, item.unwrap());
        i += 1;
    }
}

fn main() {
    let map = std::env::args().nth(1).unwrap() == "map";
    for line in io::stdin().lock().lines() {
        let v: Vec<u64> = line.unwrap().split_whitespace().map(|x| x.parse().unwrap()).collect();
        let (n, order, prune, mask, limit, retry) = (v[0], v[1], v[2], v[3], v[4], v[5] != 0);
        let key = |r| if r + 1 == n { u64::MAX } else { 3 * r };
        let mut source = Vec::new();
        for i in 0..n {
            let rank = if order == 0 { i } else if i % 2 == 0 { i / 2 } else { n - 1 - i / 2 };
            source.push(key(rank));
        }
        if map {
            let mut tree = BTreeMap::new();
            for k in source { tree.insert(k, Box::new([k, k ^ 90])); }
            if prune != 0 {
                for i in (1..n).step_by(3) { tree.remove(&key(i)).unwrap(); }
                for i in (1..n).step_by(6) {
                    let k = 3*i+1;
                    tree.insert(k, Box::new([k, k ^ 90]));
                }
            }
            println!("{}", observe(tree.into_iter(), mask, limit, retry, |h, (k, value)| {
                [k, value[0], value[1]].into_iter().fold(h, |x, y| x.wrapping_mul(33).wrapping_add(y))
            }));
        } else {
            let mut tree = BTreeSet::new();
            for k in source { tree.insert(k); }
            if prune != 0 {
                for i in (1..n).step_by(3) { assert!(tree.remove(&key(i))); }
                for i in (1..n).step_by(6) { tree.insert(3*i+1); }
            }
            println!("{}", observe(tree.into_iter(), mask, limit, retry,
                                  |h, k| h.wrapping_mul(33).wrapping_add(k)));
        }
    }
}
