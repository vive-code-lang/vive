mod views;
use views::*;
#[no_mangle]
pub unsafe extern "C" fn rust_format_raw_probe_chunk(p:*const u8,n:usize,pos:u64,batch:u64,align:u64,next:*mut u64,pts:*mut u64,duration:*mut u64)->bool{
    let size=n as u64;let Some(end)=pos.checked_add(size)else{return false};
    if !admit([read(p,n),out(next),out(pts),out(duration)]) || size==0 || size>batch || align==0 || pos%align!=0{return false}
    *next=end;*duration=size/align;*pts=if *duration!=0{pos/align}else{1u64<<63};true
}
