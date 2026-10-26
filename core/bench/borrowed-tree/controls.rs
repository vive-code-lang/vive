use std::collections::{BTreeMap,BTreeSet};

fn rank(n:u64, mode:u64, i:u64, probe:bool) -> u64 {
    let k = if mode&1 == 0 { i } else { (i.wrapping_mul(2654435761) + 109) & (n-1) };
    let hits = if mode<2 { 3 } else { 1 };
    2*k + u64::from(probe && (i&3)>=hits)
}
fn pair(x:u64) -> Box<[u64]> { Box::new([x,x^90]) }
fn fold(h:u64,x:u64) -> u64 { h.wrapping_mul(33).wrapping_add(x) }
fn observe(h:u64,x:&[u64]) -> u64 { fold(fold(h,x[0]),x[1]) }

#[no_mangle]
pub extern "C" fn run_borrowed_map(n:u64, mode:u64, out:&mut u64) -> bool {
    let mut tree = BTreeMap::new();
    for i in 0..n {
        if tree.insert(pair(rank(n,mode,i,false)),pair(i)).is_some() { return false; }
    }
    let mut h = 0;
    for i in 0..n {
        let q = pair(rank(n,mode,i,true));
        if i&1 == 0 {
            let binding = tree.get_key_value(&q);
            drop(q);
            h = match binding {
                Some((k,v)) => observe(observe(fold(h,1),k),v),
                None => fold(h,0),
            };
        } else {
            let value = tree.get(&q);
            drop(q);
            h = match value { Some(v) => observe(fold(h,1),v), None => fold(h,0) };
        }
    }
    *out = h;
    true
}

#[no_mangle]
pub extern "C" fn run_borrowed_set(n:u64, mode:u64, out:&mut u64) -> bool {
    let mut tree = BTreeSet::new();
    for i in 0..n {
        if !tree.insert(pair(rank(n,mode,i,false))) { return false; }
    }
    let mut h = 0;
    for i in 0..n {
        let q = pair(rank(n,mode,i,true));
        let resident = tree.get(&q);
        drop(q);
        h = match resident { Some(k) => observe(fold(h,1),k), None => fold(h,0) };
    }
    *out = h;
    true
}
