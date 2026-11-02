// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::slice;
extern "C"{static audio_wv_log:[u8;256];}
#[no_mangle]
pub unsafe extern "C" fn rust_audio_wv_encode(l:*const u8,nl:usize,r:*const u8,nr:usize,count:u64,channels:u64,limit:u64,big:u64,score:&mut u64)->bool{
    if count>0x7fffffff||(nl as u64)<4*count||!matches!(channels,1|2)||channels==2&&(nr as u64)<4*count{return false;}
    let left=unsafe{slice::from_raw_parts(l,nl)};let right=unsafe{slice::from_raw_parts(r,nr)};
    let mut sum=0u32;
    for i in 0..count as usize{for &plane in &[left,right][..channels as usize]{
        let bytes=plane[4*i..4*i+4].try_into().unwrap();
        let value=if big==0{i32::from_le_bytes(bytes)}else{i32::from_be_bytes(bytes)}.unsigned_abs();
        let bits=32-value.leading_zeros();let rounded=value+(value>>9);
        let idx=if bits<9{rounded<<(9-bits)}else{rounded>>(bits-9)};
        let cost=bits*256+u32::from(unsafe{audio_wv_log[(idx&255) as usize]});sum=sum.wrapping_add(cost);
        if rounded>=256&&limit as u32!=0&&cost>=limit as u32{*score=0xffffffff;return true;}
    }}
    *score=u64::from(sum);true
}
