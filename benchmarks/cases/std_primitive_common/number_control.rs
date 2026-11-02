// The original x86 control reads both the MXCSR and x87 masks. AArch64 has FPCR.
#[cfg(target_arch = "x86_64")]
#[path = "number_x86.rs"]
mod number_x86;

#[cfg(target_arch = "aarch64")]
mod arm {
    fn admitted() -> bool {
        let fpcr: u64;
        unsafe { core::arch::asm!("mrs {}, fpcr", out(reg) fpcr, options(nostack, preserves_flags)); }
        fpcr & ((1 << 24) | (3 << 22) | 0x9f00 | 3) == 0
    }

    #[no_mangle]
    pub extern "C" fn rust_float(value: u64, out: &mut u64) -> bool {
        *out = value;
        true
    }

    #[no_mangle]
    pub extern "C" fn rust_positive(value: u64, out: &mut u64) -> bool {
        if !admitted() { return false; }
        *out = (value as f64).to_bits();
        true
    }

    #[no_mangle]
    pub extern "C" fn rust_negative(value: u64, out: &mut u64) -> bool {
        if !admitted() { return false; }
        *out = (-(value.wrapping_neg() as f64)).to_bits();
        true
    }
}
