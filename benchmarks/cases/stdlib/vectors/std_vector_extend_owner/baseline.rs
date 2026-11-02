#[path = "historical.rs"] mod historical;

#[no_mangle]
pub unsafe extern "C" fn bench_extend_frame(out: *mut u8, bytes: usize, n: usize, cap: usize,
                                             first: usize, end: usize, result: *mut u64) -> bool {
    if n > cap || first > end || end > n { return false; }
    historical::vive_within(out.cast::<u64>(), bytes, n, cap, first, end, result)
}
