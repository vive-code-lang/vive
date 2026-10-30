mod trace;

#[no_mangle]
pub unsafe extern "C" fn rust_tree_trace(mode: i32, keys: *const u8, size: usize,
    plan: *const u8, steps: usize, fork: u64, out: *mut u8, capacity: usize, written: *mut u64) -> bool {
    let keys = std::slice::from_raw_parts(keys,size);
    let plan = std::slice::from_raw_parts(plan,steps);
    let output = std::slice::from_raw_parts_mut(out,capacity);
    trace::trace(mode as u8, keys, plan, fork as usize, true, output);
    *written = capacity as u64;
    true
}
