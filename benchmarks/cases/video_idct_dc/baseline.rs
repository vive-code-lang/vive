include!("idct.rs");
#[no_mangle]
pub unsafe extern "C" fn rust_video_idct_dc(p: *mut u8,n: usize,c: *mut u8,m: usize,stride: u64,out: *mut u64) -> bool {
    idct::<true>(p,n,c,m,stride,out)
}
