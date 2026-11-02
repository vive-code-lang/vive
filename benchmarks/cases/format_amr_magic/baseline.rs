mod views;
use views::*;
#[no_mangle]
pub unsafe extern "C" fn rust_format_amr_magic(p:*const u8,n:usize,score:*mut u64)->bool{
    if !admit([read(p,n),out(score)]){return false}*score=if bytes(p,n).starts_with(b"#!AMR"){100}else{0};true
}
