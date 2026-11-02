mod views;
use views::{admit, bytes, out, read};
#[no_mangle]
pub unsafe extern "C" fn rust_format_nal(src:*const u8,n:usize,result:*mut u64)->bool {
    if !admit([read(src,n),out(result)]) || n>i32::MAX as usize { return false; }
    let raw=bytes(src,n);
    let (mut i,mut removed,mut consumed)=(0,0,n);
    while n-i>=3 {
        if raw[i..i+2]==[0,0] {
            match raw[i+2] {
                1 => { consumed=i; break; }
                2 if removed!=0 => { consumed=i; break; }
                3 => { removed+=1; i+=3; continue; }
                _ => {}
            }
        }
        i+=1;
    }
    result.write(((consumed-removed) as u64)<<32 | consumed as u64); true
}
