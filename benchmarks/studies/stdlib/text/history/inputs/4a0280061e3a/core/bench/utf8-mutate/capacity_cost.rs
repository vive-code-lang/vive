#[no_mangle]
#[inline(never)]
pub fn text_storage_region(text: &mut String, action: usize, first: usize, stop: usize, floor: usize) {
    match action {
        0 => text.extend_from_within(first..stop),
        1 => text.shrink_to(floor),
        _ => text.shrink_to_fit(),
    }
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
    text_storage_region(std::hint::black_box(&mut text), action, first, stop, floor);
    let start = text.len() as u64 * 131 + text.capacity() as u64;
    *out = text.bytes().fold(start, |h,b| h.wrapping_mul(33).wrapping_add(u64::from(b)));
    true
}
