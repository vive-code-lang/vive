// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod multi;
mod view;

#[no_mangle]
pub unsafe extern "C" fn rust_opt_equal(a: *const u8, n: usize, b: *const u8, m: usize,
                                       equal: *mut u64) -> bool {
    if !multi::admitted(&[(a as usize, n), (b as usize, m)], &[equal]) { return false; }
    *equal = (n == m && (n == 0 || std::slice::from_raw_parts(a, n) == std::slice::from_raw_parts(b, m))) as u64;
    true
}
