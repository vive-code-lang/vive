// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges{include!("ranges.rs");}mod vp8{include!("range.rs");}
use ranges::{admitted,read,write,result};
#[no_mangle]
pub unsafe extern "C" fn rust_video_vp8_coeff(src:*const u8,n:usize,p:*const u8,np:usize,dst:*mut u8,nd:usize,
    high:u64,count:u64,code:u64,first:u64,ctx:u64,dc:u64,ac:u64,r:*mut u64,v:*mut u64)->bool{
    if !admitted([read(src,n),read(p,np),write(dst,nd),result(r),result(v)])||!vp8::cursor(n,high,count,code)||
        np<528||nd<32||first>1||ctx>2||dc>65535||ac>65535{return false;}
    let mut reader=vp8::Reader{src:if n==0{&[]}else{std::slice::from_raw_parts(src,n)},high:high as u32,count:count as u32,code:code as u32,pos:0};
    let last=reader.tokens(std::slice::from_raw_parts(p,np),std::slice::from_raw_parts_mut(dst,nd),first as usize,ctx as usize,dc as u32,ac as u32);
    (*r,*v)=reader.outputs(last,5);true
}
