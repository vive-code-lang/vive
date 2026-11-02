include!(env!("VIVE_LIST_STOCK"));
#[no_mangle]
pub extern "C" fn rust_list_clear(n: u64, mode: u64, holes: u64, out: &mut u64) -> bool {
    *out = rust_clear(n, mode, holes);
    true
}
