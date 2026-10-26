use std::collections::{btree_map::Entry, BTreeMap};

fn index(n: u64, mode: u64, i: u64) -> u64 {
    if mode == 0 { i } else { i.wrapping_mul(2654435761).wrapping_add(109) & (n - 1) }
}

fn pair(rank: u64) -> Box<[u64]> { Box::new([rank, rank ^ 90]) }

fn observe(h: u64, data: &[u64]) -> u64 {
    h.wrapping_mul(33).wrapping_add(data[0]).wrapping_mul(33).wrapping_add(data[1])
}

fn run(n: u64, mode: u64, hits: u64, output: &mut u64) -> bool {
    let mut tree = BTreeMap::new();
    let mut h = 0;
    for i in 0..n {
        let Entry::Vacant(entry) = tree.entry(pair(index(n, mode, i))) else { return false; };
        entry.insert(pair(i));
    }
    for i in 0..n {
        let k = index(n, mode, i) + if (i & 3) < hits { 0 } else { n };
        match tree.entry(pair(k)) {
            Entry::Occupied(mut entry) => {
                h = observe(observe(h, entry.key()), entry.get());
                drop(entry.insert(pair(n + i)));
            }
            Entry::Vacant(entry) => h = observe(h, &entry.into_key()),
        }
    }
    while let Some((key, value)) = tree.pop_first() {
        h = observe(observe(h, &key), &value);
    }
    *output = h;
    true
}

#[no_mangle]
pub extern "C" fn run_entry_hits(n: u64, mode: u64, output: &mut u64) -> bool {
    run(n, mode, 3, output)
}

#[no_mangle]
pub extern "C" fn run_entry_misses(n: u64, mode: u64, output: &mut u64) -> bool {
    run(n, mode, 1, output)
}
