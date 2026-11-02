// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::mem::{align_of, size_of};

pub fn admits(words: *const u64, count: usize, required: usize, out: *mut u64) -> bool {
    let input = words as usize;
    let result = out as usize;
    if words.is_null() || out.is_null() || input % align_of::<u64>() != 0 || count < required {
        return false;
    }
    let Some(bytes) = count.checked_mul(size_of::<u64>()) else { return false };
    let Some(input_last) = input.checked_add(bytes - 1) else { return false };
    let Some(result_last) = result.checked_add(size_of::<u64>() - 1) else { return false };
    input_last < result || result_last < input
}
