// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges {include!("ranges.rs");}
use ranges::{admitted,write,result};
#[no_mangle]
pub unsafe extern "C" fn rust_video_intra_edges(p:*mut u8,n:usize,coeff:*mut u8,nc:usize,taps:*mut u8,nt:usize,
                                                origin:u64,stride:u64,side:u64,mode:u64,operation:u64,out:*mut u64)->bool{
    if !admitted([write(p,n),write(coeff,nc),write(taps,nt),result(out)]) ||
        mode>1 || operation>2 || !matches!(side,4|8){return false;}
    let (filter,add,reverse)=(operation!=1,operation!=0,(stride as i64)<0);
    let (pitch,n)=((stride as i64).unsigned_abs(),n as u64);
    if (filter && (side!=8||nt<50)) || (add && (nc as u64)<2*side*side) ||
        pitch<side || n<side || origin>n-side {return false;}
    if pitch>(if reverse{origin}else{n-side-origin})/(side-1){return false;}
    if mode==0 && pitch>(if reverse{n-side-origin}else{origin}){return false;}
    if mode==1 && (origin==0 || (reverse && pitch>(origin-1)/(side-1))){return false;}
    let addr=|x:i64,y:i64|(origin as i64+x+y*stride as i64) as usize;
    let mut edge=[0u8;8];
    for i in 0..side as i64 {edge[i as usize]=*p.add(if mode==0 {addr(i,-1)} else {addr(-1,i)});}
    for i in 0..side as usize{
        let mut sample=if filter {edge[i]} else {*p.add(if mode==0 {addr(i as i64,-1)} else {addr(-1,i as i64)})};
        if filter{
            let first=edge[i.saturating_sub(1)] as u16;
            let last=edge[(i+1).min(side as usize-1)] as u16;
            sample=((first+2*sample as u16+last+2)/4) as u8;
            let slot=2*(if mode==0 {9+i} else {7-i});
            *taps.add(slot)=sample;*taps.add(slot+1)=0;
        }
        for j in 0..side as usize {
            let (x,y)=if mode==0 {(i,j)} else {(j,i)};
            if add {
                let k=2*(y*side as usize+x);
                sample=sample.wrapping_add(*coeff.add(k));
                std::ptr::write_bytes(coeff.add(k),0,2);
            }
            *p.add(addr(x as i64,y as i64))=sample;
        }
    }
    *out=side*side;
    true
}
