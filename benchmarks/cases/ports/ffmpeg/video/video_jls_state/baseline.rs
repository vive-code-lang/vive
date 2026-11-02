// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges {include!("ranges.rs");}
use ranges::{admitted,write};
unsafe fn fill32(ptr:*mut u8,n:usize,big:u64,value:u64)->bool {
    if n==0 {return true;}
    let Ok(v)=u32::try_from(value) else {return false};
    let bytes=if big==0 {v.to_le_bytes()} else {v.to_be_bytes()};
    for item in std::slice::from_raw_parts_mut(ptr,n).chunks_exact_mut(4) {item.copy_from_slice(&bytes);}
    n%4==0
}
#[no_mangle]
pub unsafe extern "C" fn rust_video_jls_state(a:*mut u8,na:usize,b:*mut u8,nb:usize,c:*mut u8,nc:usize,
                                               counts:*mut u8,nn:usize,runs:*mut u8,nr:usize,big:u64,seed:u64)->bool {
    if !admitted([write(a,na),write(b,nb),write(c,nc),write(counts,nn),write(runs,nr)]) {return false;}
    if !fill32(a,na,big,seed)||!fill32(counts,nn,big,1) {return false;}
    for (ptr,n) in [(b,nb),(c,nc),(runs,nr)] {if n>0 {std::ptr::write_bytes(ptr,0,n);}}
    true
}
