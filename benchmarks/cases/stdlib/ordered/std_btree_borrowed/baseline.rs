use std::collections::{BTreeMap, BTreeSet};
type Key = Box<[u64]>;
type LookupMap = BTreeMap<Key, Key>;
type LookupSet = BTreeSet<Key>;
fn pair(x: u64) -> Key { Box::new([x, x ^ 90]) }
include!("control_body.rs");

#[no_mangle]
pub extern "C" fn rust_std_btree_borrowed(n: u64, scenario: u64, result: &mut u64) -> bool {
    let mode = scenario >> 1;
    if scenario & 1 == 0 { run_borrowed_map(n, mode, result) }
    else { run_borrowed_set(n, mode, result) }
}
