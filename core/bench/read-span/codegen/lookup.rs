#![no_std]
#[no_mangle]
pub unsafe extern "C" fn lookup(p: *const u64, n: usize, out: *mut u64) -> bool {
    if n == 0 { return false; }
    let view = core::slice::from_raw_parts(p, n);
    let Some(&value) = view.get(view[0] as usize) else { return false };
    *out = value;
    true
}
