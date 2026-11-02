mod views;
use views::*;
include!("subviewer_clock.rs");
#[no_mangle]
pub unsafe extern "C" fn rust_format_subviewer_probe(p:*const u8,n:usize,max:u64,score:*mut u64,effect:*mut u64)->bool{
    if !admit([read(p,n),out(score),out(effect)]){return false}
    let src=bytes(p,n);let b=src.strip_prefix(&[239,187,191]).unwrap_or(src);let mut e=0;
    *score=if clock(b,max,true,&mut e).is_some_and(|(_,_,i)|b.get(i).is_some_and(|x|*x!=0)){50}
        else if b.starts_with(b"[INFORMATION]"){33}else{0};*effect=e;true
}
