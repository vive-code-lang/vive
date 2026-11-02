#[no_mangle]
#[inline(never)]
pub fn text_extend_region(text: &mut String, first: usize, stop: usize) {
    text.extend_from_within(first..stop);
}

#[no_mangle]
#[inline(never)]
pub fn text_shrink_region(text: &mut String, floor: usize) {
    text.shrink_to(floor);
}

#[no_mangle]
#[inline(never)]
pub fn text_fit_region(text: &mut String) {
    text.shrink_to_fit();
}

#[no_mangle]
pub unsafe extern "C" fn vive_storage_work(
    ptr: *const u8, n: usize, extra: usize, action: usize, first: usize, stop: usize,
    floor: usize, clear: usize, out: *mut u64,
) -> bool {
    let raw = std::slice::from_raw_parts(ptr, n);
    let Ok(mut text) = String::from_utf8(raw.to_vec()) else { return false };
    text.reserve_exact(extra);
    if clear == 1 { text.clear(); }
    let owner = std::hint::black_box(&mut text);
    match action {
        0 => text_extend_region(owner, first, stop),
        1 => text_shrink_region(owner, floor),
        _ => text_fit_region(owner),
    }
    let start = text.len() as u64 * 131 + text.capacity() as u64;
    *out = text.bytes().fold(start, |h,b| h.wrapping_mul(33).wrapping_add(u64::from(b)));
    true
}
