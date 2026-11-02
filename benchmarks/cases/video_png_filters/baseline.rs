include!("original.rs");
#[no_mangle]
pub unsafe extern "C" fn rust_video_png_filters(s:*const u8,n:usize,p:*const u8,pn:usize,d:*mut u8,cap:usize,k:u64,b:u64,out:*mut u64)->bool{
    rust_png(s,n,p,pn,d,cap,k,b,out)
}
