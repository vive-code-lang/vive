// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod range {include!("ranges.rs");}use range::*;
#[no_mangle]pub unsafe extern "C" fn rust_video_hflip(s:*const u8,n:usize,d:*mut u8,cap:usize,count:u64,u:u64,out:*mut u64)->bool{
    if !admitted([read(s,n),write(d,cap),result(out)]) || !matches!(u,1|3) || count>n.min(cap) as u64/u{return false;}
    let len=(count*u) as usize;
    if len>0 {let s=std::slice::from_raw_parts(s,len);let d=std::slice::from_raw_parts_mut(d,len);
        if u==1 {for(o,&i) in d.iter_mut().zip(s.iter().rev()){*o=i;}}
        else {for(o,i) in d.chunks_exact_mut(3).zip(s.chunks_exact(3).rev()){o.copy_from_slice(i);}}
    }
    out.write(len as u64);true
}
