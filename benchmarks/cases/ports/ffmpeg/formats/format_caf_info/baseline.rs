mod views;
use views::*;
#[no_mangle]
pub unsafe extern "C" fn rust_format_caf_info(p:*const u8,n:usize,d:*mut u8,cap:usize,stored:u64,consumed:*mut u64,next:*mut u64,ended:*mut u64)->bool{
    if !admit([read(p,n),write(d,cap),out(consumed),out(next),out(ended)]) || stored>=cap as u64{return false}
    let zero=bytes(p,n).iter().position(|&b|b==0);let text=zero.unwrap_or(n);let count=text.min(cap-1-stored as usize);
    if count!=0{std::ptr::copy_nonoverlapping(p,d.add(stored as usize),count)}
    if zero.is_some(){*d.add(stored as usize+count)=0}
    *consumed=(text+usize::from(zero.is_some())) as u64;*next=stored+count as u64;*ended=u64::from(zero.is_some());true
}
