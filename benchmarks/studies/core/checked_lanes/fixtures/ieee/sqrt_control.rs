#[no_mangle]
pub unsafe extern "C" fn rust_sqrt(src: *const u8, dst: *mut u8, bytes: usize) {
    let input = unsafe { std::slice::from_raw_parts(src, bytes) };
    let output = unsafe { std::slice::from_raw_parts_mut(dst, bytes) };
    for (word, result) in input.chunks_exact(4).zip(output.chunks_exact_mut(4)) {
        let x = f32::from_le_bytes(word.try_into().unwrap());
        result.copy_from_slice(&x.sqrt().to_le_bytes());
    }
}
