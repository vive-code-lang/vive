// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
fn admitted(bits: u64, width: u64) -> bool {
    if !(1..=64).contains(&width) { return false; }
    let limit = (width + 1022) << 52;
    let magnitude = bits & (u64::MAX >> 1);
    match (bits >> 63, width) {
        (0, _) => magnitude < limit,
        (_, 1..=52) => magnitude < limit + (1_u64 << (53 - width)),
        _ => magnitude <= limit,
    }
}
#[cfg(target_arch = "x86_64")]
unsafe fn integer(value: f64) -> u64 {
    use std::arch::x86_64::{_mm_cvttsd_si64, _mm_set_sd};
    _mm_cvttsd_si64(_mm_set_sd(value)) as u64
}
#[cfg(target_arch = "aarch64")]
unsafe fn integer(value: f64) -> u64 {
    let output: u64;
    std::arch::asm!("fcvtzs {output:x}, {input:d}", input = in(vreg) value,
                    output = out(reg) output, options(nomem, nostack));
    output
}
#[no_mangle]
pub unsafe extern "C" fn rust_ff_avexpr_bitwise(lhs: u64, rhs: u64, width: u64,
                                                 use_or: u64, result: *mut u64) -> bool {
    if result.is_null() || !admitted(lhs, width) || !admitted(rhs, width) { return false; }
    let left = integer(f64::from_bits(lhs));
    let right = integer(f64::from_bits(rhs));
    *result = if use_or != 0 { left | right } else { left & right };
    true
}
