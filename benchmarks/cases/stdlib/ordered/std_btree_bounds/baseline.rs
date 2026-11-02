use std::collections::BTreeMap;
use std::ops::Bound::{Excluded,Included,Unbounded};

#[no_mangle]
// Adapted from f850b4edc:core/bench/btree-bounds/controls.rs.
pub extern "C" fn rust_std_btree_bounds(n: u64, _owned: u64, out: &mut u64) -> bool {
    let (mixed, passes) = (1, 2);
    let key=|i:u64| if i+1==n { u64::MAX } else { i*3 };
    let payload=|k:u64| Box::new([k,k^90]);
    let mut tree=BTreeMap::new();
    for i in 0..n {
        let rank=if i&1==0 {i/2} else {n-i/2-1};
        let k=key(rank);tree.insert(k,payload(k));
    }
    for i in (1..n).step_by(3) { tree.remove(&key(i)); }
    for i in (1..n).step_by(6) { let k=3*i+1;tree.insert(k,payload(k)); }
    let mut h=7u64;
    for pass in 0..passes { for i in 0..n {
        let mut rank=i+7*pass;
        if mixed!=0 { rank=rank.wrapping_mul(2654435761).wrapping_add(109); }
        let flags=i&3;
        let q=if i&63==63 { u64::MAX } else { 3*(rank&(n-1))+flags };
        let result=match flags {
            0=>tree.range((Included(q),Unbounded)).next(),
            1=>tree.range((Excluded(q),Unbounded)).next(),
            2=>tree.range((Unbounded,Included(q))).next_back(),
            _=>tree.range((Unbounded,Excluded(q))).next_back(),
        };
        h=h.wrapping_mul(33);
        if let Some((&k,owner))=result {
            h=h.wrapping_add(k).wrapping_mul(33).wrapping_add(owner[0])
                .wrapping_mul(33).wrapping_add(owner[1]);
        }
    }}
    *out=h;
    true
}
