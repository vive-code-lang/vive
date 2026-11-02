// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::slice;
const COEFF:[u32;16]=[0x3f5b84a8,0xbf03b5ff,0x3f61b9d8,0xbef186db,0x3f731add,0xbea07303,0x3f7bba81,0xbe3a4774,
    0x3f7eda41,0xbdc1b01d,0x3f7fc8fd,0xbd27cb87,0x3f7ff965,0xbc68a11d,0x3f7fff8d,0xbb727b46];
#[no_mangle]
pub unsafe extern "C" fn rust_audio_mp3_alias(hybrid:*mut u8,n:usize,scratch:*mut u8,cap:usize,block:u64,mixed:u64,big:u64,out:&mut u64)->bool{
    if block>3||mixed>1||big>1||n<2304{return false;}
    let bands=if block==2{mixed as usize}else{31};if cap<bands*64{return false;}
    let plane=unsafe{slice::from_raw_parts_mut(hybrid,n)};let tmp=unsafe{slice::from_raw_parts_mut(scratch,bands*64)};
    for band in 0..bands{for j in 0..8{
        let base=18*(band+1);let (left,right)=(4*(base-j-1),4*(base+j));
        let load=|i|{let b=plane[i..i+4].try_into().unwrap();if big==0{f32::from_le_bytes(b)}else{f32::from_be_bytes(b)}};
        let (x,y)=(load(left),load(right));let (c,s)=(f32::from_bits(COEFF[2*j]),f32::from_bits(COEFF[2*j+1]));
        for (side,(i,value)) in [(left,x*c-y*s),(right,x*s+y*c)].into_iter().enumerate(){
            let at=64*band+8*j+4*side;tmp[at..at+4].copy_from_slice(&value.to_le_bytes());
            plane[i..i+4].copy_from_slice(&if big==0{value.to_le_bytes()}else{value.to_be_bytes()});
        }
    }}
    *out=bands as u64;true
}
