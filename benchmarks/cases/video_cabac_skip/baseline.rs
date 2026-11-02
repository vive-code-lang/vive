// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges {include!("ranges.rs");}
mod cabac {include!("cabac.rs");}
use ranges::{admitted,read,write,result};
#[no_mangle]
pub unsafe extern "C" fn rust_video_cabac_skip(src:*const u8,n:usize,table:*const u8,nt:usize,states:*mut u8,ns:usize,
                                                low:u64,range:u64,pos:u64,index:u64,out:*mut u64)->bool{
    if !admitted([read(src,n),read(table,nt),write(states,ns),result(out)])||n<4||pos>n as u64||nt<1280||ns<1024||
        index>=1024||low>u32::MAX as u64||!(256..=510).contains(&range){return false;}
    let mut rc=cabac::Reader{src:std::slice::from_raw_parts(src,n),table:std::slice::from_raw_parts(table,nt),
        states:std::slice::from_raw_parts_mut(states,ns),low:low as u32,range:range as u32,pos:pos as usize};
    let Some(bit)=rc.regular(index as usize)else{return false};
    let code=if bit==0{0}else{let Some(end)=rc.terminate()else{return false};1+u64::from(end)};
    let delta=rc.pos as u64-pos;
    if delta>4{return false;}
    *out=u64::from(rc.low)|(u64::from(rc.range)<<32)|(delta<<42)|(code<<45);
    true
}
