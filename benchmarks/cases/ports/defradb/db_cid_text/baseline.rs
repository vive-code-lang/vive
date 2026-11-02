// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
const DIGITS: &[u8;32] = b"abcdefghijklmnopqrstuvwxyz234567";

#[no_mangle]
pub unsafe extern "C" fn rust_stored_cid_text(input: *const u8, len: usize,
    output: *mut u8, capacity: usize, written: *mut u64) -> bool {
    if len > 86 || capacity < 1+(len*8).div_ceil(5) { return false; }
    let bytes = std::slice::from_raw_parts(input,len);
    let dest = std::slice::from_raw_parts_mut(output,capacity);
    dest[0] = b'b';
    let mut position = 1;
    let mut chunks = bytes.chunks_exact(5);
    for chunk in &mut chunks {
        let bits = u64::from_be_bytes([0,0,0,chunk[0],chunk[1],chunk[2],chunk[3],chunk[4]]);
        for shift in [35,30,25,20,15,10,5,0] {
            dest[position] = DIGITS[((bits >> shift) & 31) as usize];
            position += 1;
        }
    }
    let mut pending = 0u32;
    let mut width = 0;
    for &byte in chunks.remainder() {
        pending = (pending << 8) | u32::from(byte);
        width += 8;
        while width >= 5 {
            width -= 5;
            dest[position] = DIGITS[((pending >> width) & 31) as usize];
            position += 1;
        }
    }
    if width != 0 {
        dest[position] = DIGITS[((pending << (5-width)) & 31) as usize];
        position += 1;
    }
    *written = position as u64;
    true
}
