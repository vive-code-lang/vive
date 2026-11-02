#[path = "historical.rs"] mod historical;

#[no_mangle]
pub unsafe extern "C" fn bench_resize_frame(out: *mut u8, bytes: usize, n: usize, cap: usize, pivot: usize,
                                             target: usize, stop: u64, method: u64, result: *mut u64) -> bool {
    if cap > isize::MAX as usize / 8 { return false; }
    historical::vive_resize(out.cast::<u64>(), bytes, n, cap, pivot, target, stop, method, result)
}
