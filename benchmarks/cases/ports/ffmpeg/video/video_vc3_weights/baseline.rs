// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
include!("ranges.rs");

#[no_mangle]
pub unsafe extern "C" fn rust_video_vc3_weights(input: *const u8, size: usize,
                                                output: *mut u8, capacity: usize,
                                                scale: u64, big: u64) -> bool {
    if size < 64 || capacity < 256 || scale > 2047 ||
       !admitted([Span(input as usize, size, false), Span(output as usize, capacity, true)]) {
        return false;
    }
    let input = std::slice::from_raw_parts(input, 64);
    let output = std::slice::from_raw_parts_mut(output, 256);
    for (weight, word) in input.iter().zip(output.chunks_exact_mut(4)) {
        let value = u32::from(*weight) * scale as u32;
        word.copy_from_slice(&if big == 0 {value.to_le_bytes()} else {value.to_be_bytes()});
    }
    true
}
