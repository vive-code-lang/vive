// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::slice;
#[no_mangle]
pub unsafe extern "C" fn rust_audio_wv_clip(src:*const u8,n:usize,dst:*mut u8,cap:usize,hybrid:u64,
    minimum:u64,maximum:u64,declared:u64,post:u64)->bool{
    if n>cap||n%4!=0{return false;}
    let (low,high)=((minimum as i32)>>declared,(maximum as i32)>>declared);
    let input=unsafe{slice::from_raw_parts(src,n)};
    let output=unsafe{slice::from_raw_parts_mut(dst,n)};
    for (a,b) in input.chunks_exact(4).zip(output.chunks_exact_mut(4)){
        let mut x=i32::from_le_bytes(a.try_into().unwrap());
        if hybrid!=0{x=x.clamp(low,high);}
        b.copy_from_slice(&x.wrapping_shl(post as u32).to_le_bytes());
    }
    true
}
