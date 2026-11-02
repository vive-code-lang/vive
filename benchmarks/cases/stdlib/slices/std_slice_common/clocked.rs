#[path="historical.rs"]
mod historical;

extern "C" {
    fn slice_clock_begin(mark: u64) -> bool;
    fn slice_clock_end(mark: u64) -> bool;
    fn slice_clock_elapsed(reset: u64, ticks: &mut u64) -> bool;
}

#[no_mangle]
pub extern "C" fn vive_resident_query(n: u64, mode: u64, result: &mut u64) -> bool {
    if n == u64::MAX { return unsafe { slice_clock_elapsed(mode, result) }; }
    let state = historical::state_make(n, mode);
    unsafe {
        slice_clock_begin(0);
        let ok = historical::state_query(&*state, mode, result);
        slice_clock_end(0);
        historical::state_drop(state);
        ok
    }
}
