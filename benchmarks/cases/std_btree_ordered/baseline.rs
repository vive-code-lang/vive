include!("controls.rs");

#[no_mangle]
pub extern "C" fn rust_std_btree_ordered(n: u64, scenario: u64, result: &mut u64) -> bool {
    let mode = scenario >> 1;
    if scenario & 1 == 0 { run_ordered_map(n, mode, result) }
    else { run_ordered_set(n, mode, result) }
}
