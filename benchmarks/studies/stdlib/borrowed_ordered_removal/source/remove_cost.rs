use std::collections::BTreeMap;

extern "C" { fn tree_start(); fn tree_stop(); }

fn measure<const ENTRY: bool>(n: u64, count: u64, mode: u64, out: &mut u64) -> bool {
    let mut tree = BTreeMap::new();
    for i in 0..n {
        let key = 2 * if i % 2 == 0 { i / 2 } else { n - 1 - i / 2 };
        tree.insert(key, key + 11);
    }
    let mut h: u64 = 7;
    unsafe { tree_start(); }
    for i in 0..count {
        let key = 2 * i + match mode { 0 => 0, 1 => 1, _ => i & 1 };
        let observed = if ENTRY {
            tree.remove_entry(&key).map(|(k, v)| k ^ v)
        } else {
            tree.remove(&key).map(|v| key ^ v)
        };
        h = h.wrapping_mul(33).wrapping_add(observed.unwrap_or(0));
    }
    unsafe { tree_stop(); }
    for (k, v) in tree {
        h = h.wrapping_mul(33).wrapping_add(k).wrapping_mul(33).wrapping_add(v);
    }
    *out = h;
    true
}

#[no_mangle]
pub extern "C" fn vive_measure_entry(n: u64, count: u64, mode: u64, out: &mut u64) -> bool {
    measure::<true>(n, count, mode, out)
}

#[no_mangle]
pub extern "C" fn vive_measure_value(n: u64, count: u64, mode: u64, out: &mut u64) -> bool {
    measure::<false>(n, count, mode, out)
}
