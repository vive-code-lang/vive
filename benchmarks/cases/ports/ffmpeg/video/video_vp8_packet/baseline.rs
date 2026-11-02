// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges{include!("ranges.rs");}
use ranges::{admitted,read,write,result};
fn le24(p:&[u8])->usize{usize::from(p[0])+(usize::from(p[1])<<8)+(usize::from(p[2])<<16)}
#[no_mangle]
pub unsafe extern "C" fn rust_video_vp8_packet(src:*const u8,n:usize,dst:*mut u8,nd:usize,count:u64,key:*mut u64,version:*mut u64,show:*mut u64,
    width:*mut u64,height:*mut u64,start:*mut u64,size:*mut u64,wrote:*mut u64)->bool{
    if !admitted([read(src,n),write(dst,nd),result(key),result(version),result(show),result(width),result(height),result(start),result(size),result(wrote)])||
       !count.is_power_of_two()||count>8||nd<8*count as usize||n<3{return false;}
    let p=std::slice::from_raw_parts(src,n);let d=std::slice::from_raw_parts_mut(dst,nd);
    let tag=le24(p);let part=tag>>5;let intra=tag&1==0;let at=if intra{10}else{3};
    if part==0||at+part>=n{return false;}
    let (w,h)=if intra{
        if p[3..6]!=[0x9d,1,0x2a]{return false;}
        let w=u16::from_le_bytes([p[6],p[7]])&0x3fff;let h=u16::from_le_bytes([p[8],p[9]])&0x3fff;
        if w==0||h==0{return false;}(w,h)
    }else{(0,0)};
    let count=count as usize;let table=at+part;let mut data=table+3*(count-1);if data>n{return false;}
    for (i,record) in d.chunks_exact_mut(8).take(count).enumerate(){
        let len=if i+1==count{n-data}else{le24(&p[table+3*i..])};if len>n-data{return false;}
        record[..4].copy_from_slice(&(data as u32).to_le_bytes());record[4..].copy_from_slice(&(len as u32).to_le_bytes());data+=len;
    }
    *key=u64::from(intra);*version=((tag>>1)&7)as u64;*show=((tag>>4)&1)as u64;*width=u64::from(w);*height=u64::from(h);
    *start=at as u64;*size=part as u64;*wrote=(count*8)as u64;true
}
