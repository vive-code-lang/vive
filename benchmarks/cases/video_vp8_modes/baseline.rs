// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges{include!("ranges.rs");}mod vp8{include!("range.rs");}
use ranges::{admitted,read,write,result};
#[no_mangle]
pub unsafe extern "C" fn rust_video_vp8_modes(src:*const u8,n:usize,dst:*mut u8,nd:usize,top:*mut u8,nt:usize,left:*mut u8,nl:usize,
                                               high:u64,count:u64,code:u64,key:u64,r:*mut u64,v:*mut u64)->bool{
    if !admitted([read(src,n),write(dst,nd),write(top,nt),write(left,nl),result(r),result(v)])||
        !vp8::cursor(n,high,count,code)||key>1||nd<16||nt<4||nl<4{return false;}
    let mut reader=vp8::Reader{src:if n==0{&[]}else{std::slice::from_raw_parts(src,n)},high:high as u32,count:count as u32,code:code as u32,pos:0};
    if !reader.modes(std::slice::from_raw_parts_mut(dst,nd),std::slice::from_raw_parts_mut(top,nt),std::slice::from_raw_parts_mut(left,nl),key!=0){return false;}
    (*r,*v)=reader.outputs(0,0);true
}
