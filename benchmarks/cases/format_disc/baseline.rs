mod views;
use views::*;
#[no_mangle]
pub unsafe extern "C" fn rust_format_disc(p:*mut u8,n:usize,tag:u64,samples:u64,packet:*mut u64,assignment:*mut u64)->bool {
    let channels=[0u64,1,0,2,3,3,4,4,5,6,7,8,0,0,0,0];
    if !admit([write(p,n),out(packet),out(assignment)]) || n<4 {return false}
    let layout=tag>>12; let Some(&ch)=channels.get(layout as usize) else{return false};
    let bytes=match (tag>>6)&3 {1=>2,3=>3,_=>return false};
    if ch==0{return false} let body=((ch+1)&!1).wrapping_mul(bytes).wrapping_mul(samples);
    std::ptr::copy_nonoverlapping((body as u16).to_be_bytes().as_ptr(),p,2);
    std::ptr::copy_nonoverlapping((tag as u16).to_be_bytes().as_ptr(),p.add(2),2);
    *packet=body.wrapping_add(4);*assignment=layout;true
}
