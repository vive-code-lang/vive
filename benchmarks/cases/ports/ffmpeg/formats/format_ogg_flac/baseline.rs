mod views;
use views::*;
#[no_mangle]
pub unsafe extern "C" fn rust_format_ogg_flac(p:*const u8,n:usize,action:*mut u64,offset:*mut u64,length:*mut u64)->bool{
    if !admit([read(p,n),out(action),out(offset),out(length)]){return false}
    let b=bytes(p,n);let (kind,at,span)=if n>5 && b.starts_with(b"\x7fFLAC"){(1,0,0)} else if b.first().is_some_and(|x|x&127==4){(2,n.min(4),n.saturating_sub(4))}else{(0,0,0)};
    *action=kind;*offset=at as u64;*length=span as u64;true
}
