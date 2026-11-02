// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::slice;
#[no_mangle]
pub unsafe extern "C" fn rust_audio_lpc(src:*const u8,bytes:usize,dst:*mut u8,cap:usize,n:u64,stage:u64,count:&mut u64)->bool{
    let n=n as usize;
    if !matches!(n,256|4096)||stage>1||bytes<n*if stage==0{4}else{8}||cap<if stage==0{8*n}else{72}{return false;}
    let src=unsafe{slice::from_raw_parts(src,bytes)};
    let out=unsafe{slice::from_raw_parts_mut(dst,cap)};
    let mut store=|i:usize,x:f64|out[8*i..8*i+8].copy_from_slice(&x.to_le_bytes());
    if stage==0{
        let sample=|i:usize|f64::from(i32::from_le_bytes(src[4*i..4*i+4].try_into().unwrap()));
        let half=n/2;let c=2.0/(n-1) as f64;
        for lane in 0..4{
            let mut t=(c+(3-lane) as f64)-half as f64;
            for offset in (0..half).step_by(4){
                let left=half-offset-4+lane;let right=half+offset+3-lane;
                let w=(-t).mul_add(t,1.0);
                store(left,sample(left)*w);store(right,sample(right)*w);t+=4.0;
            }
            if lane==0{
                t=((t-4.0)+1.0)-1.0;let w=(-t).mul_add(t,1.0);
                store(0,sample(0)*w);store(n-1,sample(n-1)*w);
            }
        }
        *count=n as u64;
    }else{
        let load=|i:usize|f64::from_le_bytes(src[8*i..8*i+8].try_into().unwrap());
        for lag in 0..=8{
            let mut even=1.0;let mut odd=0.0;
            for i in lag..n{let product=load(i)*load(i-lag);if i%2==0{even+=product;}else{odd+=product;}}
            store(lag,even+odd);
        }
        *count=9;
    }
    true
}
