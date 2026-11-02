#[no_mangle]
pub unsafe extern "C" fn vive_valid_utf8(data: *const u8, n: usize) -> bool {
    std::str::from_utf8(unsafe { std::slice::from_raw_parts(data, n) }).is_ok()
}
