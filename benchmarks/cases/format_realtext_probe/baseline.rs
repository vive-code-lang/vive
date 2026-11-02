mod views;
use views::*;
#[no_mangle]
pub unsafe extern "C" fn rust_format_realtext_probe(p:*const u8,n:usize,score:*mut u64)->bool{
    if !admit([read(p,n),out(score)]){return false}*score=if bytes(p,n).get(..7).is_some_and(|v|v.eq_ignore_ascii_case(b"<window")){50}else{0};true
}
