mod view;mod multi;
#[no_mangle]
pub unsafe extern "C" fn rust_opt_stores(dst:*mut u8,n:usize,mut i:u64,mut left:u64,v:u64,
    status:*mut u64,cursor:*mut u64,rest:*mut u64)->bool {
    if !multi::admitted(&[(dst as usize,n)],&[status,cursor,rest]) {return false}
    loop {
        if v>65535 || i>n as u64 || (n as u64)-i<2 {*status=0;*cursor=i;*rest=left;return true}
        std::ptr::copy_nonoverlapping((v as u16).to_le_bytes().as_ptr(),dst.add(i as usize),2);
        i+=2;left=left.wrapping_sub(1);if left==0 {break}
    }
    *status=1;*cursor=i;*rest=0;true
}
