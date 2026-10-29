use std::{hint::black_box, slice, str};

fn scan(bytes:&[u8])->u64 {
    match str::from_utf8(bytes) {
        Ok(s)=>(s.len() as u64)<<3,
        Err(e)=>((e.valid_up_to() as u64)<<3)+e.error_len().unwrap_or(0) as u64+1,
    }
}
#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn vive_scan(p:*const u8,n:usize,result:&mut u64)->bool {
    let bytes=if n==0 {&[]} else {unsafe {slice::from_raw_parts(p,n)}};
    *result=scan(bytes);true
}
#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn vive_owned(p:*const u8,n:usize,dst:*mut u8,cap:usize,index:u64,offset:u64,result:&mut u64)->bool {
    let bytes=if n==0 {&[]} else {unsafe {slice::from_raw_parts(p,n)}};
    let Ok(view)=str::from_utf8(bytes) else{return false};
    let owned=black_box(view.to_owned());
    let output=if cap==0 {&mut []} else {unsafe {slice::from_raw_parts_mut(dst,cap)}};
    let Ok(off)=usize::try_from(offset) else{return false};
    if off>cap || n>cap-off{return false}
    output[off..off+n].copy_from_slice(owned.as_bytes());
    *result=(owned.len() as u64)*4+(owned.is_empty() as u64)*2+owned.is_char_boundary(index as usize) as u64;
    true
}
