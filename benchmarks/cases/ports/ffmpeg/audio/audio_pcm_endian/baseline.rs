// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::slice;
#[no_mangle]
pub unsafe extern "C" fn rust_audio_pcm_endian(src:*const u8,n:usize,dst:*mut u8,cap:usize,unit:u64,written:&mut u64)->bool{
    let width=unit as usize;
    if !matches!(width,4|8)||n%width!=0||cap<n{return false;}
    let input=unsafe{slice::from_raw_parts(src,n)};let output=unsafe{slice::from_raw_parts_mut(dst,n)};
    if width==4{
        for (x,y) in input.chunks_exact(4).zip(output.chunks_exact_mut(4)){y.copy_from_slice(&u32::from_le_bytes(x.try_into().unwrap()).to_be_bytes());}
    }else{
        for (x,y) in input.chunks_exact(8).zip(output.chunks_exact_mut(8)){y.copy_from_slice(&u64::from_le_bytes(x.try_into().unwrap()).to_be_bytes());}
    }
    *written=n as u64;true
}
