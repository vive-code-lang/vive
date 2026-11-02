#[path = "historical.rs"] mod historical;

#[no_mangle]
pub extern "C" fn bench_vector_resize(n: u64, cap: u64, target: u64, seed: u64, out: &mut u64) -> bool {
    if target > isize::MAX as u64 / 8 { return false; }
    historical::rust_resize_work(n, cap, target, seed, out)
}
