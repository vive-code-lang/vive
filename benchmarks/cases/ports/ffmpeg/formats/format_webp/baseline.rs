mod views;
use views::{admit,bytes,out,read};
#[no_mangle]
pub unsafe extern "C" fn rust_format_webp(src:*const u8,n:usize,pos:u64,
        kind:*mut u64,size:*mut u64,data:*mut u64,next:*mut u64)->bool {
    if !admit([read(src,n),out(kind),out(size),out(data),out(next)]) || pos>n as u64 || n-(pos as usize)<8 { return false; }
    let p=bytes(src,n); let i=pos as usize;
    let tag=u32::from_be_bytes(p[i..i+4].try_into().unwrap()) as u64;
    let length=u32::from_le_bytes(p[i+4..i+8].try_into().unwrap()) as u64;
    let at=pos+8; let padded=length+(length&1);
    if padded>n as u64-at || (length&1!=0 && p[(at+length) as usize]!=0) { return false; }
    kind.write(tag); size.write(length); data.write(at); next.write(at+padded); true
}
