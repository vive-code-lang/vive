#[path="historical.rs"]
mod historical;
extern "C" { fn slice_clock_elapsed(reset: u64, ticks: &mut u64) -> bool; }
#[cfg(word)]
const KIND: u64 = 0;
#[cfg(single)]
const KIND: u64 = 1;
#[cfg(double)]
const KIND: u64 = 2;

#[no_mangle]
pub unsafe extern "C" fn vive_typed_copy(input: *const u8, _: usize, output: *mut u8, _: usize,
        n: usize, capacity: u64, m: usize, _: usize, count: usize, first: usize, _: usize,
        result: &mut u64) -> bool {
    if n == usize::MAX { return unsafe { slice_clock_elapsed(capacity, result) }; }
    unsafe { historical::stock_copy_worker(KIND, input.cast(), output.cast(), n, m, first, count); }
    *result = (n as u64)*4+1;
    true
}
