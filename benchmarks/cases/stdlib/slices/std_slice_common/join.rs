#[path="historical.rs"]
mod historical;
extern "C" { fn slice_clock_elapsed(reset: u64, out: &mut u64) -> bool; }
#[no_mangle]
pub extern "C" fn vive_join_region(n: usize, width: usize, gap: usize, out: &mut u64) -> bool {
    if n == usize::MAX { return unsafe { slice_clock_elapsed(width as u64, out) }; }
    historical::vive_measure_join(n,width,gap,out)
}
