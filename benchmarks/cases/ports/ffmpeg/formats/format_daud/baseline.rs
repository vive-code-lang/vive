mod views;
use views::*;
#[no_mangle]
pub unsafe extern "C" fn rust_format_daud(p:*mut u8,n:usize,size:u64,used:*mut u64)->bool {
    if !admit([write(p,n),out(used)]) || n<2 {return false}
    std::ptr::copy_nonoverlapping((size as u16).to_be_bytes().as_ptr(),p,2);
    if n<4 {return false}
    std::ptr::copy_nonoverlapping([0x80,0x10].as_ptr(),p.add(2),2);
    *used=4; true
}
