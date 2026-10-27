#![no_std]
use core::arch::asm;

#[inline(always)]
fn admitted() -> bool {
    let mut mxcsr = 0_u32;
    let mut x87 = 0_u16;
    unsafe {
        asm!("stmxcsr [{}]", in(reg) &mut mxcsr, options(nostack, preserves_flags));
        asm!("fnstcw [{}]", in(reg) &mut x87, options(nostack, preserves_flags));
    }
    mxcsr & (0x8040 | 0x6000 | 0x1f80) == 0x1f80 && x87 & 0x0c3f == 0x003f
}

#[no_mangle]
pub extern "C" fn rust_float(payload: u64, out: &mut u64) -> bool {
    *out = payload;
    true
}

#[no_mangle]
pub extern "C" fn rust_positive_direct(payload: u64, out: &mut u64) -> bool {
    *out = (payload as f64).to_bits();
    true
}

#[no_mangle]
pub extern "C" fn rust_negative_direct(payload: u64, out: &mut u64) -> bool {
    *out = (-(payload.wrapping_neg() as f64)).to_bits();
    true
}

#[no_mangle]
pub extern "C" fn rust_positive(payload: u64, out: &mut u64) -> bool {
    admitted() && rust_positive_direct(payload, out)
}

#[no_mangle]
pub extern "C" fn rust_negative(payload: u64, out: &mut u64) -> bool {
    admitted() && rust_negative_direct(payload, out)
}
