use std::collections::{BTreeMap, BTreeSet};

fn lifecycle<C: Default>(
    n: u64, mode: u64,
    insert: impl Fn(&mut C, u64),
    remove: impl Fn(&mut C, u64),
    len: impl Fn(&C) -> usize,
    clear: impl Fn(&mut C),
) -> u64 {
    let kind = mode % 8;
    let key = |i| if i + 1 == n { u64::MAX } else { 3 * i };
    let rounds = match kind { 0 => 0, 3 | 5 => 4, 4 => 2, _ => 1 };
    let refill = match kind { 1 => 0, 5 => n / 16, _ => n };
    let mut tree = C::default();
    for i in 0..n {
        let rank = if i % 2 == 0 { i / 2 } else { n - 1 - i / 2 };
        insert(&mut tree, key(rank));
    }
    if kind == 4 {
        for i in (1..n).step_by(3) { remove(&mut tree, key(i)); }
        for i in (1..n).step_by(6) { insert(&mut tree, 3 * i + 1); }
    }
    let mut h = 7u64;
    for r in 0..=rounds {
        h = h.wrapping_mul(33).wrapping_add(len(&tree) as u64);
        if r == rounds { break; }
        if mode / 8 == 1 { tree = C::default(); } else { clear(&mut tree); }
        for i in 0..refill { insert(&mut tree, r * 65537 + refill - i); }
    }
    h
}

#[no_mangle]
pub extern "C" fn run_map_clear(n: u64, mode: u64, out: &mut u64) -> bool {
    *out = lifecycle(n, mode,
        |t: &mut BTreeMap<u64,Box<[u64;2]>>, k| { t.insert(k, Box::new([k, k ^ 90])); },
        |t,k| { t.remove(&k); }, BTreeMap::len, BTreeMap::clear);
    true
}

#[no_mangle]
pub extern "C" fn run_set_clear(n: u64, mode: u64, out: &mut u64) -> bool {
    *out = lifecycle(n, mode,
        |t: &mut BTreeSet<u64>, k| { t.insert(k); },
        |t,k| { t.remove(&k); }, BTreeSet::len, BTreeSet::clear);
    true
}
