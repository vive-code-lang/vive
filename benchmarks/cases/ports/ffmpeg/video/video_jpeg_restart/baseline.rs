// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges{include!("ranges.rs");}use ranges::{admitted,read,result};
#[no_mangle]
pub unsafe extern "C" fn rust_video_jpeg_restart(p:*const u8,n:usize,used:*mut u64,interval:*mut u64,valid:*mut u64)->bool{
    if !admitted([read(p,n),result(used),result(interval),result(valid)]){return false;}
    let s=if n==0{&[]}else{std::slice::from_raw_parts(p,n)};let ok=n>=4&&s[..2]==[0,4];
    *used=if ok{4}else{n.min(2)as u64};*interval=if ok{u64::from(u16::from_be_bytes([s[2],s[3]]))}else{0};*valid=u64::from(ok);true
}
