extern "C" {
    fn queue_mark(active: u64) -> bool;
    fn queue_clock_ns() -> u64;
}

// Rust cdylibs hide symbols contributed by linked C objects.
#[no_mangle]
pub extern "C" fn queue_rust_clock_ns() -> u64 { unsafe { queue_clock_ns() } }
