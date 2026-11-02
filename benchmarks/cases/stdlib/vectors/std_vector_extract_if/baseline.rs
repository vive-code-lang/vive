#[path = "historical.rs"] mod historical;

#[no_mangle]
pub extern "C" fn bench_vector_extract(n: u64, first: u64, end: u64, action: u64, out: &mut u64) -> bool {
    if action < 4 && (first > end || end > n) { return false; }
    historical::rust_extract_work(n, first, end, action, out)
}
