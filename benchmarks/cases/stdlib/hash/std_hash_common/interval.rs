// Rust cdylib export lists contain Rust symbols. Forward the interval accessors
// so the driver can read the same provider linked into all four libraries.
include!("original/clock.rs");

extern "C" {
    fn hash_bench_reset();
    fn hash_bench_read(count: *mut u64) -> u64;
}

#[no_mangle]
pub unsafe extern "C" fn rust_hash_bench_reset() { hash_bench_reset(); }

#[no_mangle]
pub unsafe extern "C" fn rust_hash_bench_read(count: *mut u64) -> u64 { hash_bench_read(count) }
