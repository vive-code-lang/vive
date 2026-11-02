// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::slice;
#[no_mangle]
pub unsafe extern "C" fn rust_audio_pcm_maps(src:*const u8,bytes:usize,dst:*mut u8,cap:usize,mode:u64,written:&mut u64)->bool{
    let (input,output)=match mode{0=>(1,1),1..=3=>(2,2),4=>(4,4),5=>(2,3),6=>(3,2),_=>return false};
    let size=(bytes/input)*output;if bytes%input!=0||size>cap{return false;}
    let src=unsafe{slice::from_raw_parts(src,bytes)};let dst=unsafe{slice::from_raw_parts_mut(dst,size)};
    match mode{
        0=>for (x,y) in src.iter().zip(dst.iter_mut()){*y=*x^128;},
        1=>dst.copy_from_slice(src),
        2|3=>{let bias=if mode==3{0x8000}else{0};
            for (x,y) in src.chunks_exact(2).zip(dst.chunks_exact_mut(2)){y.copy_from_slice(&(u16::from_le_bytes(x.try_into().unwrap())^bias).to_be_bytes());}},
        4=>for (x,y) in src.chunks_exact(4).zip(dst.chunks_exact_mut(4)){y.copy_from_slice(&(u32::from_le_bytes(x.try_into().unwrap())^0x80000000).to_be_bytes());},
        5=>for (x,y) in src.chunks_exact(2).zip(dst.chunks_exact_mut(3)){
            let word=u32::from(u16::from_le_bytes(x.try_into().unwrap()).reverse_bits())<<4;
            y[0] = (word >> 16) as u8;
            y[1] = (word >> 8) as u8;
            y[2] = word as u8;},
        _=>for (x,y) in src.chunks_exact(3).zip(dst.chunks_exact_mut(2)){
            let word=u32::from_be_bytes([0,x[0],x[1],x[2]])>>4;
            y.copy_from_slice(&(word as u16).reverse_bits().to_le_bytes());},
    }
    *written=size as u64;true
}
