include!("cost.rs");

#[no_mangle]
pub unsafe extern "C" fn rust_sort(data: *mut u8, len: usize, first: usize, n: usize,
                                   width: usize, out: &mut u64) -> bool {
    if width != 8 || first > len || n > (len - first) / width { return false; }
    unsafe { rust_record_sort(data.add(first), n) };
    *out = 0;
    true
}
