mod view;
#[no_mangle]
pub unsafe extern "C" fn rust_opt_byte_sum(p:*const u8,n:usize,start:u64,stop:u64,out:*mut u64)->bool {
    if !view::admitted(p as usize,n,out) {return false}
    if start<stop && stop>n as u64 {return false}
    let mut sum=0u64;
    for i in start..stop {sum+=*p.add(i as usize) as u64;}
    *out=sum;true
}
