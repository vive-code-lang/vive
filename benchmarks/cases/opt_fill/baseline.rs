mod view;
#[no_mangle]
pub unsafe extern "C" fn rust_opt_fill(p:*mut u8,n:usize,at:u64,value:u64,out:*mut u64)->bool {
    if !view::admitted(p as usize,n,out) || at>n as u64 {return false}
    let count=(n-at as usize)/2;
    if count!=0 && value>u16::MAX as u64 {return false}
    let pair=(value as u16).to_be_bytes();
    for i in 0..count {std::ptr::copy_nonoverlapping(pair.as_ptr(),p.add(at as usize+2*i),2);}
    *out=(count*2) as u64;true
}
