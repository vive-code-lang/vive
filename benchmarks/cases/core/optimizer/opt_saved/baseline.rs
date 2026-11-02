extern "C" { fn opt_private_copy(data:*const u64,n:usize,out:*mut u64)->bool; }
#[no_mangle]
pub unsafe extern "C" fn opt_apply(data:*mut u64,n:usize,out:*mut u64)->bool {
    if n==0 {return false} let a=std::slice::from_raw_parts_mut(data,n); if a[0]>=n as u64 {return false}
    *out=a[1..=a[0] as usize].iter().fold(0u64, |v,x| v.wrapping_mul(33)^x); true
}
#[no_mangle]
pub unsafe extern "C" fn rust_opt_saved(data:*const u64,n:usize,out:*mut u64)->bool {opt_private_copy(data,n,out)}
