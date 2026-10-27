#[no_mangle]
pub unsafe extern "C" fn rust_swap(data: *mut u8, size: usize, width: usize, exchanged: *mut u64) -> bool {
    if width > size / 2 { return false; }
    if width > 0 {
        let bytes = unsafe { std::slice::from_raw_parts_mut(data, 2 * width) };
        let (left, right) = bytes.split_at_mut(width);
        left.swap_with_slice(right);
    }
    unsafe { exchanged.write(width as u64) };
    true
}
