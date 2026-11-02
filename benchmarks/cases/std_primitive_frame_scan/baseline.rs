#[path = "scanner.rs"]
mod scanner;

#[no_mangle]
pub unsafe extern "C" fn rust_scan_frames(data: *const u8, size: usize, out: &mut u64) -> bool {
    *out = scanner::vive_scan(data, size) as u64;
    true
}
