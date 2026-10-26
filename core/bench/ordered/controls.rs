use std::collections::{btree_map::Entry, BTreeMap, BTreeSet};

fn index(n: u64, mode: u64, i: u64) -> u64 {
    if mode == 0 { i } else { i.wrapping_mul(2654435761).wrapping_add(109) & (n - 1) }
}

fn fold(h: u64, x: u64) -> u64 { h.wrapping_mul(33).wrapping_add(x) }

fn payload(id: u64) -> Box<[u64]> { Box::new([id, id ^ 90]) }

fn observe(h: u64, key: u64, data: &[u64]) -> u64 {
    fold(fold(fold(h, key), data[0]), data[1])
}

fn scan(tree: &mut BTreeMap<u64, Box<[u64]>>, start: u64, limit: u64, mut h: u64) -> u64 {
    for (&key, data) in tree.range_mut(start..).take(limit as usize) {
        h = observe(h, key, data);
        data[1] ^= 7;
    }
    h
}

#[no_mangle]
pub extern "C" fn run_ordered_map(n: u64, mode: u64, out: &mut u64) -> bool {
    let mut tree = BTreeMap::new();
    let mut h = 0;
    for i in 0..n {
        if tree.insert(index(n, mode, i), payload(i)).is_some() { return false; }
    }
    for i in 0..n/2 {
        let key = index(n, mode, i);
        let data = payload(n+i);
        match tree.entry(key) {
            Entry::Occupied(_) => h = observe(h, key, &data),
            Entry::Vacant(entry) => { entry.insert(data); return false; }
        }
    }
    for i in 0..n {
        let key = index(n, mode, i) + (i & 1) * n;
        h = fold(h, u64::from(tree.contains_key(&key)));
    }
    for i in (0..n).step_by(127) { h = scan(&mut tree, index(n, mode, i), 16, h); }
    h = scan(&mut tree, 0, n, h);
    for i in 0..n/2 {
        let key = 2 * index(n/2, mode, i);
        let Some((k, data)) = tree.remove_entry(&key) else { return false; };
        h = observe(h, k, &data);
    }
    if tree.len() as u64 != n-n/2 { return false; }
    while let Some((key, data)) = tree.pop_first() { h = observe(h, key, &data); }
    *out = h;
    true
}

#[no_mangle]
pub extern "C" fn run_ordered_set(n: u64, mode: u64, out: &mut u64) -> bool {
    let mut set = BTreeSet::new();
    let mut h = 0;
    for i in 0..n {
        if !set.insert(index(n, mode, i)) { return false; }
    }
    for i in 0..n/2 {
        let key = index(n, mode, i);
        if set.insert(key) { return false; }
        h = fold(h, key);
    }
    for i in 0..n {
        let key = index(n, mode, i) + (i & 1) * n;
        h = fold(h, u64::from(set.contains(&key)));
    }
    for i in 0..n/2 {
        let key = 2 * index(n/2, mode, i);
        let Some(stored) = set.take(&key) else { return false; };
        h = fold(h, stored);
    }
    if set.len() as u64 != n-n/2 { return false; }
    while let Some(key) = set.pop_first() { h = fold(h, key); }
    *out = h;
    true
}
