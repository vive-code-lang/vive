// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod view;

#[no_mangle]
pub unsafe extern "C" fn rust_opt_xor(src: *const u8, n: usize, dst: *mut u8, m: usize,
                                     mask: u64, written: *mut u64) -> bool {
    if !view::admitted(src as usize, n, written) || !view::admitted(dst as usize, m, written) ||
       !view::disjoint(src as usize, n, dst as usize, m) { return false; }
    if n > m || n % 3 != 0 || (n != 0 && mask > 0xffffff) { return false; }
    for i in (0..n).step_by(3) {
        *dst.add(i) = *src.add(i + 2) ^ mask as u8;
        *dst.add(i + 1) = *src.add(i + 1) ^ (mask >> 8) as u8;
        *dst.add(i + 2) = *src.add(i) ^ (mask >> 16) as u8;
    }
    *written = n as u64;
    true
}
