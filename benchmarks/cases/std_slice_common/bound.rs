#[path="historical.rs"]
mod historical;
extern "C" { fn slice_clock_elapsed(reset: u64, out: &mut u64) -> bool; }
#[no_mangle]
pub extern "C" fn vive_bound_sort(n: u64, cut: u64, which: u64, shape: u64, out: &mut u64) -> bool {
    if n == u64::MAX { return unsafe { slice_clock_elapsed(cut, out) }; }
    unsafe { historical::vive_sort_case(n,cut,which,shape,out) }
}
