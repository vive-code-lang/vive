mod view;
#[no_mangle]
pub unsafe extern "C" fn rust_opt_narrow(p:*const u8,n:usize,seed:u64,count:u64,out:*mut u64)->bool {
    if !view::admitted(p as usize,n,out) {return false}
    if count>n as u64 {return false}
    let mut state=seed as u32;
    for i in 0..count as usize {state^=*p.add(i) as u32;state=(if state&1!=0 {state^0xedb88320} else {state>>1})>>8;}
    *out=state as u64;true
}
