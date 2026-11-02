include!("src/stock.rs");
include!("region.rs");

#[no_mangle]
pub extern "C" fn run_exact(n: usize, cap: usize, pivot: usize, extra: usize, turns: usize, out: &mut u64) -> bool {
    let mut tags = vec![0u64; n];
    let mut actual = 0;
    if !unsafe { vive_reserve(tags.as_mut_ptr(), n * 8, n, cap, pivot, extra, turns, &mut actual) } {
        return false;
    }
    *out = tags.into_iter().rev().fold(actual, |h, tag| h.wrapping_mul(257).wrapping_add(tag));
    true
}
