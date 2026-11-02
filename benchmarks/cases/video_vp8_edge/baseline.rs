// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges{include!("ranges.rs");}
use ranges::{admitted,read,write,result};
#[no_mangle]
pub unsafe extern "C" fn rust_video_vp8_edge(src:*const u8,ns:usize,dst:*mut u8,nd:usize,width:u64,height:u64,tile:u64,x:u64,y:u64,count:*mut u64)->bool{
    if !admitted([read(src,ns),write(dst,nd),result(count)])||!(1..=21).contains(&width)||!(1..=21).contains(&height)||
        !(1..=21).contains(&tile)||x>65535||y>65535||(ns as u64)<width*height||(nd as u64)<tile*21{return false;}
    let src=std::slice::from_raw_parts(src,ns);let dst=std::slice::from_raw_parts_mut(dst,nd);
    let (sx,sy)=(x as i16 as i32,y as i16 as i32);let w=width as usize;let side=tile as usize;
    let left=(-sx).clamp(0,side as i32)as usize;let first=sx.clamp(0,w as i32)as usize;let middle=(w-first).min(side-left);
    for (i,out) in dst.chunks_exact_mut(21).take(side).enumerate(){
        let row=(sy+i as i32).clamp(0,height as i32-1)as usize*w;let input=&src[row..row+w];
        out[..left].fill(input[0]);out[left..left+middle].copy_from_slice(&input[first..first+middle]);
        out[left+middle..side].fill(input[w-1]);
    }
    *count=tile*tile;true
}
