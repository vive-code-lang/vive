mod view;
#[no_mangle]
pub unsafe extern "C" fn rust_opt_copy(src:*const u8,n:usize,dst:*mut u8,m:usize,out:*mut u64)->bool {
    if !view::admitted(src as usize,n,out)||!view::admitted(dst as usize,m,out)||!view::disjoint(src as usize,n,dst as usize,m)||n>m {return false}
    if n>0 {std::ptr::copy_nonoverlapping(src,dst,n)}
    *out=n as u64;true
}
