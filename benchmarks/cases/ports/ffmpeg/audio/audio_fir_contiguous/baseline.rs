// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::slice;
#[no_mangle]
pub unsafe extern "C" fn rust_audio_fir_contiguous(src:*const u8,n:usize,bank:*const u8,b:usize,schedule:*const u8,
    selections:usize,out:*mut u8,cap:usize,count:&mut u64)->bool{
    if selections!=1024||cap<512{return false;}
    let input=unsafe{slice::from_raw_parts(src,n)};let coeff=unsafe{slice::from_raw_parts(bank,b)};
    let slots=unsafe{slice::from_raw_parts(schedule,selections)};let output=unsafe{slice::from_raw_parts_mut(out,512)};
    for (selector,dst) in slots.chunks_exact(8).zip(output.chunks_exact_mut(4)){
        let start=u32::from_le_bytes(selector[..4].try_into().unwrap()) as usize;
        let row=u32::from_le_bytes(selector[4..].try_into().unwrap()) as usize;
        let Some(x)=input.get(start..start+128) else{return false;};
        let Some(y)=coeff.get(row..row+128) else{return false;};
        let mut acc=[0.0f32;8];
        for (i,(s,c)) in x.chunks_exact(4).zip(y.chunks_exact(4)).enumerate(){
            acc[i%8]=f32::from_le_bytes(s.try_into().unwrap()).mul_add(f32::from_le_bytes(c.try_into().unwrap()),acc[i%8]);
        }
        for i in 0..4{acc[i]+=acc[i+4];}
        let (left,right)=(acc[0]+acc[2],acc[1]+acc[3]);
        std::hint::black_box(((acc[2]+acc[6])+left,(acc[3]+acc[7])+left));
        dst.copy_from_slice(&(left+right).to_le_bytes());
    }
    *count=128;true
}
