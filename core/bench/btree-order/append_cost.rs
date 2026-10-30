use std::collections::{BTreeMap, BTreeSet};

extern "C" { fn tree_start(); fn tree_stop(); }

fn source_key(n: u64, i: u64, shape: u64) -> u64 {
    match shape { 0 => 2*i+1, 1 => 2*i, 2 => 2*(n+i), _ => 4*i }
}

fn fold(h: &mut u64, x: u64) { *h = h.wrapping_mul(33).wrapping_add(x); }

#[no_mangle]
pub extern "C" fn vive_measure_map(n: u64, m: u64, shape: u64, out: &mut u64) -> bool {
    let mut tree = BTreeMap::new();
    let mut source = BTreeMap::new();
    for i in 0..n { tree.insert(2*i, 2*i+2000000); }
    for i in 0..m {
        let k=source_key(n,i,shape);
        source.insert(k,k+3000000);
    }
    unsafe { tree_start(); }
    tree.append(&mut source);
    unsafe { tree_stop(); }
    let mut h=7;
    for (k,v) in tree { fold(&mut h,k); fold(&mut h,v); }
    fold(&mut h,0xfeed);
    for (k,v) in source { fold(&mut h,k); fold(&mut h,v); }
    *out=h;
    true
}

#[no_mangle]
pub extern "C" fn vive_measure_set(n: u64, m: u64, shape: u64, out: &mut u64) -> bool {
    let mut tree = BTreeSet::new();
    let mut source = BTreeSet::new();
    for i in 0..n { tree.insert(2*i); }
    for i in 0..m { source.insert(source_key(n,i,shape)); }
    unsafe { tree_start(); }
    tree.append(&mut source);
    unsafe { tree_stop(); }
    let mut h=7;
    for k in tree { fold(&mut h,k); }
    fold(&mut h,0xfeed);
    for k in source { fold(&mut h,k); }
    *out=h;
    true
}
