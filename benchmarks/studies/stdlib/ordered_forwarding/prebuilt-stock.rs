#[path = "TRACE_RS"]
mod trace;
use std::collections::BTreeMap;
type Tree=BTreeMap<u64,u64>;
#[no_mangle]
pub unsafe extern "C" fn phase_prepare(keys:*const u8,n:usize) -> *mut Tree {
    Box::into_raw(Box::new(trace::build_map(std::slice::from_raw_parts(keys,n))))
}
#[no_mangle]
pub unsafe extern "C" fn phase_run(tree:&Tree,plan:*const u8,n:usize,fork:u64,out:*mut u8,cap:usize,written:&mut u64)->bool {
    trace::replay_map(tree,MODE,std::slice::from_raw_parts(plan,n),fork as usize,true,std::slice::from_raw_parts_mut(out,cap));
    *written=cap as u64;true
}
#[no_mangle]
pub unsafe extern "C" fn phase_drop(tree:*mut Tree) { drop(Box::from_raw(tree)); }
