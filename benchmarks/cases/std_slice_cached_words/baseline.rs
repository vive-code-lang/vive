#[path="historical.rs"]
mod historical;
extern "C" { fn slice_clock_elapsed(reset: u64, result: &mut u64) -> bool; }

#[no_mangle]
pub extern "C" fn vive_cached_case(n: u64, cut: u64, reverse: u64, shape: u64, result: &mut u64) -> bool {
    if n == u64::MAX { return unsafe { slice_clock_elapsed(cut, result) }; }
    historical::vive_sort_case(n, cut, reverse, shape, result)
}
