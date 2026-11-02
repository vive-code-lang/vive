include!("owned_control.rs");

#[no_mangle]
pub unsafe extern "C" fn rust_owned_bytes(src: *const u8, n: usize, dst: *mut u8, cap: usize,
                                          action: u64, cut: usize, out: &mut u64) -> bool {
    *out = stock(std::slice::from_raw_parts(src,n),std::slice::from_raw_parts_mut(dst,cap),action,cut);
    true
}
