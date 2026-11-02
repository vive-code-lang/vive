#[no_mangle]
pub unsafe extern "C" fn rust_swap16(src: *const u8, n: usize, dst: *mut u8,
                                     cap: usize, out: &mut u64) -> bool {
    if n % 2 != 0 || cap < n { return false; }
    let input = std::slice::from_raw_parts(src, n);
    let output = std::slice::from_raw_parts_mut(dst, n);
    for (s, d) in input.chunks_exact(2).zip(output.chunks_exact_mut(2)) {
        d.copy_from_slice(&u16::from_le_bytes([s[0], s[1]]).to_be_bytes());
    }
    *out = n as u64;
    true
}
