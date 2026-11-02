// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod range {include!("ranges.rs");} use range::*;
#[no_mangle]
pub unsafe extern "C" fn rust_video_nal_unpack(src:*const u8,n:usize,dst:*mut u8,cap:usize,pos:*mut u8,pc:usize,track:u64,out:*mut u64)->bool {
    if !admitted([read(src,n),write(dst,cap),write(pos,pc),result(out)]) || n>i32::MAX as usize {return false;}
    let bytes=if n==0 {&[]} else {std::slice::from_raw_parts(src,n)};
    let (mut start,mut i,mut written,mut saved)=(0,0,0,0);
    while n-i>=3 {
        let Some(offset)=bytes[i..n-2].iter().position(|&v| v==0) else {break};
        i+=offset;
        if bytes[i+1]!=0 {i+=2;continue;}
        if bytes[i+2]==1 {break;}
        if bytes[i+2]!=3 {i+=1;continue;}
        let count=i+2-start;if count>cap-written{return false;}
        std::ptr::copy_nonoverlapping(src.add(start),dst.add(written),count);
        written+=count;i+=3;start=i;
        if track!=0 {if pc-saved<4{return false;}pos.add(saved).cast::<u32>().write_unaligned(((written-1) as u32).to_le());saved+=4;}
    }
    let count=n-start;if count>cap-written{return false;}
    if count!=0 {std::ptr::copy_nonoverlapping(src.add(start),dst.add(written),count);}
    out.write((written+count) as u64);true
}
