// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges {include!("ranges.rs");}
use ranges::{admitted,read,write,result};
#[no_mangle]
pub unsafe extern "C" fn rust_video_vflip(src:*const u8,sn:usize,dst:*mut u8,dn:usize,origin:u64,stride:u64,
                                           out:u64,pitch:u64,width:u64,rows:u64,written:*mut u64)->bool{
    if !admitted([read(src,sn),write(dst,dn),result(written)])||rows%2!=0{return false;}
    for y in 0..rows{
        let a=origin.wrapping_add(y.wrapping_mul(stride));
        let to=rows-2-(y&!1)+(y&1);
        let b=out.wrapping_add(to.wrapping_mul(pitch));
        if a>sn as u64||b>dn as u64||width>sn as u64-a||width>dn as u64-b{return false;}
        if width>0{std::ptr::copy_nonoverlapping(src.add(a as usize),dst.add(b as usize),width as usize);}
    }
    *written=rows;true
}
