extern "C" { fn opt_private_copy(data:*const u64,n:usize,out:*mut u64)->bool; }
#[no_mangle]
pub unsafe extern "C" fn opt_apply(data:*mut u64,n:usize,out:*mut u64)->bool {
    if n==0 {return false} let a=std::slice::from_raw_parts_mut(data,n); let limit=a[0] as usize; if limit>n {return false}
    let mut scratch=vec![0u64;limit]; let mut value=0u64;
    for i in 1..limit {scratch[i]=a[i];a[i]=a[i].wrapping_add(scratch[i]).wrapping_add(value);value=value.wrapping_mul(33)^a[i];}
    *out=value; true
}
#[no_mangle]
pub unsafe extern "C" fn rust_opt_mirror(data:*const u64,n:usize,out:*mut u64)->bool {opt_private_copy(data,n,out)}
