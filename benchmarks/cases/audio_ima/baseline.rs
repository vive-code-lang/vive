// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::slice;
// IMA/DVI ADPCM Recommended Practices 3.00, section 6.1.
const STEPS:[i32;89]=[7,8,9,10,11,12,13,14,16,17,19,21,23,25,28,31,34,37,41,45,50,55,60,66,73,80,88,97,107,118,130,143,157,173,190,209,230,253,279,307,337,371,408,449,494,544,598,658,724,796,876,963,1060,1166,1282,1411,1552,1707,1878,2066,2272,2499,2749,3024,3327,3660,4026,4428,4871,5358,5894,6484,7132,7845,8630,9493,10442,11487,12635,13899,15289,16818,18500,20350,22385,24623,27086,29794,32767];
#[no_mangle]
pub unsafe extern "C" fn rust_audio_ima(src:*const u8,n:usize,dst:*mut u8,cap:usize,
                                        channels:u64,channel:u64,written:&mut u64)->bool {
    if !(1..=2).contains(&channels)||channel>=channels{return false;}
    let (ch,side)=(channels as usize,channel as usize);
    if n<4*ch||n%(4*ch)!=0{return false;}
    let src=unsafe{slice::from_raw_parts(src,n)};
    if src[..4*ch].chunks_exact(4).any(|h|h[2]>88){return false;}
    let needed=2+4*(n-4*ch)/ch;
    if cap<needed{return false;}
    let mut output=unsafe{slice::from_raw_parts_mut(dst,needed)}.chunks_exact_mut(2);
    let header=&src[4*side..];
    let mut x=i16::from_le_bytes([header[0],header[1]]) as i32;
    let mut index=header[2] as i32;
    output.next().unwrap().copy_from_slice(&(x as i16).to_le_bytes());
    for group in src[4*ch..].chunks_exact(4*ch) {
        for &byte in &group[4*side..4*side+4] {
            for code in [byte&15,byte>>4] {
                let step=STEPS[index as usize];
                let mut delta=step>>3;
                if code&4!=0{delta+=step;} if code&2!=0{delta+=step>>1;} if code&1!=0{delta+=step>>2;}
                x=(x+if code&8!=0{-delta}else{delta}).clamp(-32768,32767);
                index=(index+[-1,-1,-1,-1,2,4,6,8][(code&7) as usize]).clamp(0,88);
                output.next().unwrap().copy_from_slice(&(x as i16).to_le_bytes());
            }
        }
    }
    *written=needed as u64;
    true
}
