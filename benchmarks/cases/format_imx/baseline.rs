mod views;
use views::*;
#[no_mangle]
pub unsafe extern "C" fn rust_format_imx(p:*const u8,n:usize,d:*mut u8,cap:usize)->bool{
    if !admit([read(p,n),write(d,cap)]) || cap<20 || n>cap-20{return false}
    let key=[6,14,43,52,1,2,1,1,13,1,3,1,5,1,1,0];std::ptr::copy_nonoverlapping(key.as_ptr(),d,16);
    let length=0x83000000|((n as u32)&0xffffff);std::ptr::copy_nonoverlapping(length.to_be_bytes().as_ptr(),d.add(16),4);
    if n!=0{std::ptr::copy_nonoverlapping(p,d.add(20),n)}true
}
