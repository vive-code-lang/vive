// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges {include!("ranges.rs");}
use ranges::{admitted,write,result};
fn transform(a:i32,b:i32,c:i32,d:i32,walsh:bool)->[i32;4]{
    if walsh{return [a+d+b+c,a-d+b-c,a+d-b-c,a-d-b+c];}
    let (p,q)=(a+c,a-c);
    let r=(b*35468>>16)-d-(d*20091>>16);
    let s=b+(b*20091>>16)+(d*35468>>16);
    [p+s,q+r,q-r,p-s]
}
#[no_mangle]
pub unsafe extern "C" fn rust_video_vp8_transform(image:*mut u8,ni:usize,coeff:*mut u8,nc:usize,walsh:u64,dc:u64,
                                                   reverse:u64,out:*mut u64)->bool{
    if !admitted([write(image,ni),write(coeff,nc),result(out)])||walsh>1||dc>1||reverse>1||nc<32||ni<(if walsh!=0{512}else{104}){return false;}
    let image=std::slice::from_raw_parts_mut(image,ni);
    let coeff=std::slice::from_raw_parts_mut(coeff,32);
    let load=|i:usize|i32::from(i16::from_le_bytes([coeff[2*i],coeff[2*i+1]]));
    let round=if walsh!=0{3}else{4};
    let mut values=[0i32;16];
    if dc!=0{values.fill((load(0)+round)>>3);coeff[..2].fill(0);}
    else{
        for x in 0..4{
            let v=transform(load(x),load(x+4),load(x+8),load(x+12),walsh!=0);
            for y in 0..4{values[4*y+x]=i32::from(v[y]as i16);}
        }
        for row in values.chunks_exact_mut(4){
            let v=transform(row[0],row[1],row[2],row[3],walsh!=0);
            for x in 0..4{row[x]=i32::from(((v[x]+round)>>3)as i16);}
        }
        coeff.fill(0);
    }
    for (i,&v) in values.iter().enumerate(){
        if walsh!=0{image[32*i..32*i+2].copy_from_slice(&(v as i16).to_le_bytes());}
        else{
            let y=if reverse==0{i/4}else{3-i/4};let k=4+32*y+i%4;
            image[k]=(i32::from(image[k])+v).clamp(0,255)as u8;
        }
    }
    *out=16;true
}
