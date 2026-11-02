include!("text.rs");

#[no_mangle]
pub unsafe extern "C" fn vive_text_ascii_case(p: *const u8, n: usize, mode: u64, out: *mut u64) -> bool {
    if mode >= u64::MAX-1 { return vive_text_elapsed(mode, out); }
    let mut text = string(p, n);
    mark(1);
    let value = match mode {
        0 => { text.make_ascii_lowercase(); text }
        1 => { text.make_ascii_uppercase(); text }
        2 => text.to_ascii_lowercase(),
        _ => text.to_ascii_uppercase(),
    };
    mark(2);
    *out = value.bytes().fold(1u64, |h,b| h.wrapping_mul(33).wrapping_add(u64::from(b)));
    true
}
