// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges{include!("ranges.rs");}
use ranges::{admitted,write,result};
fn adjust(p:&mut u8,delta:i32){*p=(i32::from(*p)+delta).clamp(0,255)as u8;}
#[no_mangle]
pub unsafe extern "C" fn rust_video_vp8_filter(img:*mut u8,cap:usize,family:u64,vertical:u64,outer:u64,limit:u64,interior:u64,hev:u64,written:*mut u64)->bool{
    let length=if family==3{8}else{16};
    if !admitted([write(img,cap),result(written)])||family>3||vertical>1||outer>1||limit>255||interior>255||hev>255||cap<length*8{return false;}
    let img=std::slice::from_raw_parts_mut(img,cap);let (step,along)=if vertical!=0{(length,1)}else{(1,8)};
    for i in 0..length{
        let q=4*step+i*along;let p0=i32::from(img[q-step]);let p1=i32::from(img[q-2*step]);let q0=i32::from(img[q]);let q1=i32::from(img[q+step]);
        if 2*(p0-q0).abs()+((p1-q1).abs()>>1)>limit as i32{continue;}
        let variance=(p1-p0).abs()>hev as i32||(q1-q0).abs()>hev as i32;
        if family!=0&&(1..=3).any(|d|img[q-d*step].abs_diff(img[q-(d+1)*step])>interior as u8||
            img[q+d*step].abs_diff(img[q+(d-1)*step])>interior as u8){continue;}
        let narrow=family==0||variance;let include=narrow||outer!=0;
        let a=(3*(q0-p0)+if include{(p1-q1).clamp(-128,127)}else{0}).clamp(-128,127);
        if !narrow&&outer!=0{
            for k in 0..3{let delta=((27-9*k as i32)*a+63)>>7;adjust(&mut img[q-(k+1)*step],delta);adjust(&mut img[q+k*step],-delta);}
        }else{
            let f1=(a+4).clamp(-128,127)>>3;let f2=(a+3).clamp(-128,127)>>3;adjust(&mut img[q-step],f2);adjust(&mut img[q],-f1);
            if !include{let delta=(f1+1)>>1;adjust(&mut img[q-2*step],delta);adjust(&mut img[q+step],-delta);}
        }
    }
    *written=length as u64;true
}
