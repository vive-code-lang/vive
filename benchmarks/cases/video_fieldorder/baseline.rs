// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges {include!("ranges.rs");}
use ranges::{admitted,read,write,result};
#[no_mangle]
pub unsafe extern "C" fn rust_video_fieldorder(src:*const u8,sn:usize,dst:*mut u8,dn:usize,base:u64,stride:u64,
                                                width:u64,h:u64,up:u64,inplace:u64,done:*mut u64)->bool{
    if !admitted([read(src,sn),write(dst,dn),result(done)])||inplace>1{return false;}
    let (from,extent)=if inplace==1{(dst as *const u8,dn)}else{(src,sn)};
    for step in 0..h {
        let (source,to)=if h<3 {(0,0)} else if up!=0 {(if step+1<h{step+1}else{step-2},step)}
            else {let y=h-1-step;(if y==0{2}else{y-1},y)};
        let a=base.wrapping_add(source.wrapping_mul(stride));
        let b=base.wrapping_add(to.wrapping_mul(stride));
        if a>extent as u64||b>dn as u64||width>extent as u64-a||width>dn as u64-b{return false;}
        if width>0{
            if inplace==1 {std::ptr::copy(from.add(a as usize),dst.add(b as usize),width as usize);}
            else {std::ptr::copy_nonoverlapping(from.add(a as usize),dst.add(b as usize),width as usize);}
        }
    }
    *done=h;
    true
}
