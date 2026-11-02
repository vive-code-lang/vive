include!("cost.rs");

mod whole_lifecycle {
    #[no_mangle]
    extern "C" fn tree_start() {}
    #[no_mangle]
    extern "C" fn tree_stop() {}
}

#[no_mangle]
pub extern "C" fn rust_std_btree_retain(n: u64, mode: u64, result: &mut u64) -> bool {
    if mode == 0 { vive_measure_map(n, 255, 2, result) }
    else { vive_measure_set(n, 85, 2, result) }
}
