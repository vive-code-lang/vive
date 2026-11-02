use std::collections::BTreeMap;

fn drain(tree: BTreeMap<u64, u64>, h: u64) -> u64 {
    tree.into_iter().fold(h, |h, (k, v)| {
        h.wrapping_mul(33).wrapping_add(k).wrapping_mul(33).wrapping_add(v)
    })
}

#[no_mangle]
pub extern "C" fn rust_std_btree_bulk(n: u64, mode: u64, result: &mut u64) -> bool {
    let mut left = BTreeMap::new();
    for i in 0..n { left.insert(2*i, 2*i + 2000000); }
    let right = if mode == 0 {
        left.split_off(&n)
    } else {
        let mut incoming = BTreeMap::new();
        for i in 0..n {
            let key = 2*i + u64::from(mode == 1);
            incoming.insert(key, key + 3000000);
        }
        left.append(&mut incoming);
        incoming
    };
    *result = drain(right, drain(left, 7).wrapping_mul(33).wrapping_add(0xfeed));
    true
}
