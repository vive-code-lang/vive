#[no_mangle]
#[inline(never)]
pub fn xatu_ascii_query(left:&str,right:&str,mode:u64)->u64 {
    u64::from(if mode==0 { left.is_ascii() } else { left.eq_ignore_ascii_case(right) })
}

#[no_mangle]
pub unsafe extern "C" fn vive_ascii_work(a:*const u8,an:usize,b:*const u8,bn:usize,mode:u64,out:*mut u64)->bool {
    let (Ok(x),Ok(y))=(std::str::from_utf8(std::slice::from_raw_parts(a,an)),std::str::from_utf8(std::slice::from_raw_parts(b,bn))) else {return false};
    *out=xatu_ascii_query(std::hint::black_box(x),std::hint::black_box(y),mode);
    true
}
