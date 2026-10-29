use std::collections::{BTreeMap,BTreeSet};

extern "C" { fn tree_start(); fn tree_stop(); }
fn key(n: u64, shape: u64, i: u64) -> u64 {
    match shape { 0 => i+1, 1 => n-i, _ if i%2==0 => i/2+1, _ => n-i/2 }
}
fn fold(h: &mut u64, item: u64) { *h = h.wrapping_mul(33) ^ item; }

#[no_mangle]
#[inline(never)]
pub fn map_work(tree: &mut BTreeMap<u64,u64>, mask: u64, visits: &mut u64, h: &mut u64) {
    tree.retain(|rank, value| {
        *value += 256 + *visits;
        *visits += 1;
        let keep = (mask >> (rank & 7)) & 1 != 0;
        if !keep { fold(h,*rank); fold(h,*value); }
        keep
    });
}
#[no_mangle]
#[inline(never)]
pub fn set_work(tree: &mut BTreeSet<u64>, mask: u64, visits: &mut u64, h: &mut u64) {
    tree.retain(|rank| {
        *visits += 1;
        let keep = (mask >> (rank & 7)) & 1 != 0;
        if !keep { fold(h,*rank); }
        keep
    });
}

#[no_mangle]
pub extern "C" fn vive_measure_map(n:u64,mask:u64,shape:u64,h:&mut u64) -> bool {
    let mut tree = BTreeMap::new();
    for i in 0..n {
        let rank = key(n,shape,i);
        tree.insert(rank,3*rank);
    }
    let mut visits=0;
    *h=0;
    unsafe { tree_start(); }
    map_work(&mut tree,mask,&mut visits,h);
    unsafe { tree_stop(); }
    *h ^= visits;
    while let Some((rank,value)) = tree.pop_first() { fold(h,rank); fold(h,value); }
    true
}

#[no_mangle]
pub extern "C" fn vive_measure_set(n:u64,mask:u64,shape:u64,h:&mut u64) -> bool {
    let mut tree = BTreeSet::new();
    for i in 0..n { tree.insert(key(n,shape,i)); }
    let mut visits=0;
    *h=0;
    unsafe { tree_start(); }
    set_work(&mut tree,mask,&mut visits,h);
    unsafe { tree_stop(); }
    *h ^= visits;
    while let Some(rank) = tree.pop_first() { fold(h,rank); }
    true
}
