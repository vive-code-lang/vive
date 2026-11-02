mod views;
use views::*;
#[no_mangle]
pub unsafe extern "C" fn rust_format_rechunk(incoming:u64,staged:u64,target:u64,action:*mut u64,bytes:*mut u64)->bool{
    if !admit([out(action),out(bytes)]){return false}
    let (a,n)=if incoming==0{(0,0)}else if staged!=0{(2,incoming.min(target.wrapping_sub(staged)))}else{
        match incoming.cmp(&target){std::cmp::Ordering::Less=>(1,incoming),std::cmp::Ordering::Equal=>(4,incoming),std::cmp::Ordering::Greater=>(3,target)}};
    *action=a;*bytes=n;true
}
