include!("text.rs");

#[no_mangle]
pub unsafe extern "C" fn vive_text_ascii_query(p: *const u8, n: usize, q: *const u8, m: usize,
                                                mode: u64, out: *mut u64) -> bool {
    if mode >= u64::MAX-1 { return vive_text_elapsed(mode, out); }
    let left = string(p, n);
    let right = string(q, m);
    mark(1);
    *out = u64::from(if mode == 0 { left.is_ascii() } else { left.eq_ignore_ascii_case(&right) });
    mark(2);
    true
}
