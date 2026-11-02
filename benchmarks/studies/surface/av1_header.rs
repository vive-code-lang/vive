// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::mem::size_of;

unsafe fn header(input: *const u8, length: usize) -> Option<[u64; 4]> {
    if length == 0 { return None; }
    let flags = *input;
    if flags & 0x82 != 2 { return None; }
    let mut offset = if flags & 4 != 0 { 2 } else { 1 };
    let mut payload = 0u64;
    for group in 0..8 {
        if offset >= length { return None; }
        let octet = *input.add(offset);
        offset += 1;
        payload |= u64::from(octet & 0x7f) << (group * 7);
        if octet & 0x80 == 0 { break; }
    }
    let span = offset as u64 + payload;
    (span <= i32::MAX as u64).then_some([1, span, payload, u64::from((flags >> 3) & 15)])
}

#[no_mangle]
pub unsafe extern "C" fn vive_source(input: *const u8, length: usize, tag: *mut u64,
                                     span: *mut u64, payload: *mut u64, kind: *mut u64) -> bool {
    let input_start = input as usize;
    let Some(input_end) = input_start.checked_add(length.saturating_sub(1)) else { return false; };
    if length != 0 && input.is_null() { return false; }
    let outputs = [tag, span, payload, kind];
    let mut ranges = [(0, 0); 4];
    for (i, &ptr) in outputs.iter().enumerate() {
        let first = ptr as usize;
        let Some(last) = first.checked_add(size_of::<u64>() - 1) else { return false; };
        if ptr.is_null() || (length != 0 && first <= input_end && input_start <= last) {
            return false;
        }
        if ranges[..i].iter().any(|&(start, end)| first <= end && start <= last) { return false; }
        ranges[i] = (first, last);
    }
    for (out, value) in outputs.into_iter().zip(header(input, length).unwrap_or([0; 4])) {
        out.write(value);
    }
    true
}
