mod views;
use views::*;
#[no_mangle]
pub unsafe extern "C" fn rust_format_caf_fields(k:*const u8,kn:usize,v:*const u8,vn:usize,ks:*mut u64,vs:*mut u64)->bool{
    if !admit([read(k,kn),read(v,vn),out(ks),out(vs)]) || bytes(k,kn).last()!=Some(&0) || bytes(v,vn).last()!=Some(&0){return false}
    *ks=kn as u64;*vs=vn as u64;true
}
