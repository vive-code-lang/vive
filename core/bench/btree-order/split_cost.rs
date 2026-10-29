use std::collections::{BTreeMap, BTreeSet};

extern "C" { fn tree_start(); fn tree_stop(); }

fn rank(n: u64, shape: u64, i: u64) -> u64 {
    2 * match shape { 0 => i, 1 => n-1-i, _ => (31*i+17) % n } + 1
}

fn fold(h: &mut u64, value: u64) {
    *h = h.wrapping_mul(33).wrapping_add(value);
}

#[no_mangle]
pub extern "C" fn vive_measure_map(n: u64, q: u64, shape: u64, out: &mut u64) -> bool {
    let mut low = BTreeMap::new();
    for i in 0..n {
        let k=rank(n,shape,i);
        low.insert(k,k+2_000_000);
    }
    unsafe { tree_start(); }
    let high=low.split_off(&q);
    unsafe { tree_stop(); }
    let mut h=7;
    for (k,v) in low { fold(&mut h,k); fold(&mut h,v); }
    fold(&mut h,0xfeed);
    for (k,v) in high { fold(&mut h,k); fold(&mut h,v); }
    *out=h;
    true
}

#[no_mangle]
pub extern "C" fn vive_measure_set(n: u64, q: u64, shape: u64, out: &mut u64) -> bool {
    let mut low = BTreeSet::new();
    for i in 0..n { low.insert(rank(n,shape,i)); }
    unsafe { tree_start(); }
    let high=low.split_off(&q);
    unsafe { tree_stop(); }
    let mut h=7;
    for k in low { fold(&mut h,k); }
    fold(&mut h,0xfeed);
    for k in high { fold(&mut h,k); }
    *out=h;
    true
}
