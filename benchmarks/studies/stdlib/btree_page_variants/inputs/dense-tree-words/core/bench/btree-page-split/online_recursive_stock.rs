use std::collections::BTreeMap;
extern "C" {fn tree_start();fn tree_stop();}
fn rank(n:u64,shape:u64,i:u64)->u64 {
    let pos=match shape {
        0=>i,1=>n-1-i,2=>(31*i+17)%n,
        3=>{assert!(n.is_power_of_two());let mask=n-1;let mut x=(i^(i>>5)).wrapping_mul(73_244_475)&mask;x=(x^(x>>7)).wrapping_mul(295_559_667)&mask;x^(x>>3)},
        _=>unreachable!(),
    };2*pos+1
}
fn fold(h:&mut u64,x:u64) {*h=h.wrapping_mul(33).wrapping_add(x);}
#[no_mangle]
pub extern "C" fn vive_online(n:u64,q:u64,shape:u64,_width:u64,mode:u64,out:&mut u64)->bool {
    let mut tree=BTreeMap::new();for i in 0..n {let k=rank(n,shape,i);assert!(tree.insert(k,k+2_000_000).is_none());}
    unsafe{tree_start()};let mut high=tree.split_off(&q);unsafe{tree_stop()};
    if mode!=0 {assert!(tree.insert(2*n+2,76543).is_none());assert!(high.insert(0,12345).is_none());}
    if mode==2 {assert!(matches!(high.entry(0),std::collections::btree_map::Entry::Occupied(_)));}
    let mut h=7;for (k,v) in tree {fold(&mut h,k);fold(&mut h,v);}fold(&mut h,0xfeed);for(k,v) in high {fold(&mut h,k);fold(&mut h,v);}*out=h;true
}
