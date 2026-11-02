extern "C" { fn copy_input_words(dst: *mut u64, src: *const u64, n: usize); }

#[no_mangle]
pub unsafe extern "C" fn rust_copy_entry(src: *const u64, n: usize, out: *mut u64) -> bool {
    if n == 0 || src.is_null() || out.is_null() { return false; }
    let mut copy = Vec::new();
    if copy.try_reserve_exact(n).is_err() { return false; }
    unsafe { copy_input_words(copy.as_mut_ptr(), src, n); copy.set_len(n); }
    copy[0] = copy[0].wrapping_add(1);
    if n < 4 {
        if copy.try_reserve_exact(4 - n).is_err() { return false; }
        copy.resize(4, 0);
    }
    copy[3] = copy[0];
    unsafe { *out = copy[3] };
    true
}
