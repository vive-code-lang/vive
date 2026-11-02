mod views;
use views::*;
#[no_mangle]
pub unsafe extern "C" fn rust_format_caf_pakt(p:*mut u8,n:usize,fb:u64,ff:u64,size:u64,dur:u64,used:*mut u64)->bool{
    if !admit([write(p,n),out(used)]){return false}let mut at=0;
    let mut put=|v:u64| {if v>u32::MAX as u64{return false}let mut shift=if v==0{0}else{((63-v.leading_zeros())/7)*7};
        loop {if at==n{return false}*p.add(at)=((v>>shift)&127) as u8 | if shift!=0{128}else{0};at+=1;if shift==0{break}shift-=7} true};
    if (fb==0 && !put(size)) || (ff==0 && !put(dur)){return false}*used=at as u64;true
}
