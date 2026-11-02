mod views;
use views::*;
#[no_mangle]
pub unsafe extern "C" fn rust_format_chomp(p:*const u8,n:usize,used:*mut u64)->bool{
    if !admit([read(p,n),out(used)]){return false}let src=bytes(p,n);let mut end=n;
    if src.last()==Some(&0){while end>=8 && src[end-8..end]==[0;8]{end-=8}while end>0 && src[end-1]==0{end-=1}}
    *used=end as u64;true
}
