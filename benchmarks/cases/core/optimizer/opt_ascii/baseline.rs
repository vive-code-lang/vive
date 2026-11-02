// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod view;

#[no_mangle]
pub unsafe extern "C" fn rust_opt_ascii(data: *mut u8, len: usize, stop: u64, mut cursor: u64, out: *mut u64) -> bool {
    if !view::admitted(data as usize, len, out) { return false; }
    let mut byte = 231;
    while cursor < stop {
        if cursor >= len as u64 {
            if len != 0 { *data = cursor as u8; }
            return false;
        }
        byte = *data.add(cursor as usize);
        cursor += 1;
        if byte >= 128 {
            *data = byte;
            break;
        }
    }
    *out = (cursor << 8) ^ byte as u64;
    true
}
