include!("clear_clock.rs");

#[no_mangle]
pub extern "C" fn rust_std_btree_clear(n: u64, reuse: u64, result: &mut u64) -> bool {
    run_map_clear(n, if reuse == 0 { 3 } else { 19 }, result)
}
