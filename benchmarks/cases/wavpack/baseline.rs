// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::slice;

#[no_mangle]
pub unsafe extern "C" fn rust_wavpack(
    data: *const u8,
    length: usize,
    mut pos: u64,
    mut gaps: u64,
    complete: &mut u64,
    flags: &mut u64,
    next: &mut u64,
) -> bool {
    let mut packed = 1;
    let mut count = 0;
    if length != 0 && length as u64 <= u64::MAX / 8 {
        let bytes = unsafe { slice::from_raw_parts(data, length) };
        while count < 16 {
            let Some(&byte) = bytes.get((pos / 8) as usize) else { break };
            packed = (packed << 1) | u64::from((byte >> (pos % 8)) & 1);
            pos += 1;
            count += 1;
            if count < 16 {
                pos = pos.wrapping_add(gaps & 15);
                gaps >>= 4;
            }
        }
    }
    *complete = u64::from(count == 16);
    *flags = packed;
    *next = pos;
    true
}
