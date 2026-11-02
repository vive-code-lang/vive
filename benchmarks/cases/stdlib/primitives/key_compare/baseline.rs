// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::{cmp::Ordering, mem::size_of, slice};

fn admits_input(data: *const u8, len: usize, output: usize, output_last: usize) -> bool {
    if len == 0 {
        return true;
    }
    let first = data as usize;
    !data.is_null() && first.checked_add(len - 1).is_some_and(|last| {
        last < output || first > output_last
    })
}

unsafe fn bytes<'a>(data: *const u8, len: usize) -> &'a [u8] {
    if len == 0 { &[] } else { slice::from_raw_parts(data, len) }
}

#[no_mangle]
pub unsafe extern "C" fn rust_key_compare(
    left: *const u8, left_len: usize, right: *const u8, right_len: usize, order: *mut u64,
) -> bool {
    let output = order as usize;
    let Some(output_last) = output.checked_add(size_of::<u64>() - 1) else { return false };
    if order.is_null() || !admits_input(left, left_len, output, output_last)
        || !admits_input(right, right_len, output, output_last) {
        return false;
    }
    *order = match bytes(left, left_len).cmp(bytes(right, right_len)) {
        Ordering::Less => 0,
        Ordering::Equal => 1,
        Ordering::Greater => 2,
    };
    true
}
