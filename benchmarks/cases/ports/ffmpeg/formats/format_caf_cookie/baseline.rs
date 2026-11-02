mod views;
use views::*;
#[no_mangle]
pub unsafe extern "C" fn rust_format_caf_cookie(p:*const u8,n:usize,d:*mut u8,cap:usize,used:*mut u64)->bool{
    if !admit([read(p,n),write(d,cap),out(used)]) || n<12{return false}
    let src=bytes(p,n);let legacy=&src[4..12]==b"frmaalac";
    let(at,to,count)=if legacy{(12,0,36)}else{let prefix=[0,0,0,36,b'a',b'l',b'a',b'c',0,0,0,0];
        for i in (0..12).step_by(4){if cap<i+4{return false}std::ptr::copy_nonoverlapping(prefix.as_ptr().add(i),d.add(i),4)} (0,12,24)};
    let copied=count.min(n-at).min(cap.saturating_sub(to));if copied!=0{std::ptr::copy_nonoverlapping(p.add(at),d.add(to),copied)}
    if copied!=count{return false}*used=36;true
}
