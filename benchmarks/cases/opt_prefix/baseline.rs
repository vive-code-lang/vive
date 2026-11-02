#[path = "prefix.rs"] mod algorithm;
extern "C" { fn vive_prefix(data: *const u64, n: usize, out: *mut u64) -> bool; }
#[no_mangle]
pub unsafe extern "C" fn rust_opt_prefix(data: *const u64, n: usize, out: *mut u64) -> bool {
    vive_prefix(data, n, out)
}
