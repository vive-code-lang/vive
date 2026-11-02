include!("original/perf/clock.rs");

#[no_mangle]
pub extern "C" fn rust_history(n: u64, sparse: u64, passes: u64, _raw: u64, out: &mut u64) -> bool {
    *out = map(n, sparse != 0, passes);
    true
}
