mod views;

#[no_mangle]
pub unsafe extern "C" fn rust_roundtrip(s: *const u8, n: usize, d: *mut u8, cap: usize,
                                        start: usize, length: usize, offset: usize, out: *mut u64) -> bool {
    if !views::admit([views::read(s,n),views::write(d,cap),views::out(out)]) { return false; }
    let Some(input) = views::bytes(s,n).get(start..).and_then(|v| v.get(..length)) else { return false; };
    let owned = std::hint::black_box(Box::<[u8]>::from(input));
    let output = std::slice::from_raw_parts_mut(d,cap);
    let Some(dest) = output.get_mut(offset..).and_then(|v| v.get_mut(..length)) else { return false; };
    dest.copy_from_slice(&owned); *out = length as u64; true
}
