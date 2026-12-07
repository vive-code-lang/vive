// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod view;

#[no_mangle]
pub unsafe extern "C" fn rust_number_peak(p: *const u8, n: usize, low: u64, out: *mut u64) -> bool {
    if !view::admitted(p as usize, n, out) { return false; }
    const SIGN: u32 = 1 << 31;
    let reverse = if low == 0 { 0 } else { u32::MAX };
    let mut best = 0;
    for i in 0..n/4 {
        let x = u32::from_le(p.add(4*i).cast::<u32>().read_unaligned());
        let key = if x & SIGN == 0 { x ^ SIGN } else { !x };
        let valid = u32::from(x & !SIGN <= 0x7f800000).wrapping_neg();
        best = best.max((key ^ reverse) & valid);
    }
    let key = best ^ reverse;
    let bits = if best == 0 { 0x7fc00000 } else if key & SIGN == 0 { !key } else { key ^ SIGN };
    *out = u64::from(bits);
    true
}
