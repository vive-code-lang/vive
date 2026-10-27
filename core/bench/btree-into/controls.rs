use std::collections::{BTreeMap, BTreeSet};

fn key(n: u64, rank: u64) -> u64 {
    if rank + 1 == n { u64::MAX } else { 3 * rank }
}

fn changes(n: u64, mode: u64, mut insert: impl FnMut(u64, bool)) {
    for i in 0..n {
        let rank = if i % 2 == 0 { i / 2 } else { n - 1 - i / 2 };
        insert(key(n, rank), true);
    }
    if mode == 5 {
        for i in (1..n).step_by(3) { insert(key(n, i), false); }
        for i in (1..n).step_by(6) { insert(3 * i + 1, true); }
    }
}

fn consume<T>(mut iter: impl DoubleEndedIterator<Item=T> + ExactSizeIterator,
              n: u64, mode: u64, fold: impl Fn(u64, T) -> u64) -> u64 {
    let mut h = 7u64;
    let mut i = 0;
    loop {
        let len = iter.len();
        h = h.wrapping_mul(33).wrapping_add(len as u64);
        if len == 0 { break; }
        if mode == 4 && i == n / 4 {
            h = h.wrapping_mul(33).wrapping_add(17);
            break;
        }
        let back = mode == 2 || (mode >= 3 && i % 2 != 0);
        let item = if back { iter.next_back() } else { iter.next() };
        h = fold(h, item.unwrap());
        i += 1;
    }
    h
}

#[no_mangle]
pub extern "C" fn run_map_into(n: u64, mode: u64, out: &mut u64) -> bool {
    let mut tree = BTreeMap::new();
    changes(n, mode, |k, add| {
        if add { tree.insert(k, Box::new([k, k ^ 90])); }
        else { tree.remove(&k); }
    });
    *out = if mode == 0 { 0 } else {
        consume(tree.into_iter(), n, mode, |h, (key, value)| {
            [key, value[0], value[1]].into_iter().fold(h, |h, v| h.wrapping_mul(33).wrapping_add(v))
        })
    };
    true
}

#[no_mangle]
pub extern "C" fn run_set_into(n: u64, mode: u64, out: &mut u64) -> bool {
    let mut tree = BTreeSet::new();
    changes(n, mode, |k, add| {
        if add { tree.insert(k); } else { tree.remove(&k); }
    });
    *out = if mode == 0 { 0 } else {
        consume(tree.into_iter(), n, mode, |h, key| h.wrapping_mul(33).wrapping_add(key))
    };
    true
}
