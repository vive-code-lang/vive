#[no_mangle]
pub unsafe extern "C" fn rust_format_ebml(value: u64, out: *mut u64) -> bool {
    out.write((value as f64).to_bits());
    true
}
