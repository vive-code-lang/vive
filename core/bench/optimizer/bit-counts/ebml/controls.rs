#[no_mangle]
pub extern "C" fn vive_entry(value: u64, out: &mut u64) -> bool {
    *out = (value as f64).to_bits();
    true
}
