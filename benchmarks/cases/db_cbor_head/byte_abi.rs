// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
pub fn valid(data: *const u8, len: usize) -> bool {
    len == 0 || (!data.is_null() && (data as usize).checked_add(len - 1).is_some())
}

pub fn disjoint(left: *const u8, n: usize, right: *const u8, m: usize) -> bool {
    n == 0 || m == 0 || (left as usize) + (n - 1) < right as usize ||
        (right as usize) + (m - 1) < left as usize
}

pub fn with_result(data: *const u8, len: usize, result: *mut u64) -> bool {
    let width = std::mem::size_of::<u64>();
    valid(data, len) && valid(result.cast(), width) && disjoint(data, len, result.cast(), width)
}
