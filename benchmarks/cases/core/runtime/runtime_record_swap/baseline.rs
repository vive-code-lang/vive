#[no_mangle]
pub unsafe extern "C" fn rust_runtime_record_swap(data: *mut u8, len: usize, first: usize,
        count: usize, width: usize, i: usize, j: usize, field: usize, out: &mut u64) -> bool {
    if width == 0 || first > len || count > (len - first) / width || i >= count || j >= count { return false; }
    let span = unsafe { std::slice::from_raw_parts_mut(data, len) };
    let a = first + i * width;
    let b = first + j * width;
    for k in 0..width { span.swap(a + k, b + k); }
    if field > width || width - field < 4 { return false; }
    *out = u32::from_le_bytes(span[a + field..a + field + 4].try_into().unwrap()) as u64;
    true
}
