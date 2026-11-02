// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges{include!("ranges.rs");}use ranges::{admitted,read,result};
unsafe extern "C"{fn memchr(src:*const std::ffi::c_void,value:std::ffi::c_int,n:usize)->*const std::ffi::c_void;}
#[no_mangle]
pub unsafe extern "C" fn rust_video_jpeg_marker(p:*const u8,n:usize,used:*mut u64,marker:*mut u64)->bool{
    if !admitted([read(p,n),result(used),result(marker)]){return false;}
    let s=if n==0{&[]}else{std::slice::from_raw_parts(p,n)};let mut pos=0;
    while pos<n{
        let hit=memchr(s.as_ptr().add(pos).cast(),255,n-pos).cast::<u8>();if hit.is_null(){break;}
        pos=hit.offset_from(p)as usize+1;while pos<n&&s[pos]==255{pos+=1;}if pos==n{break;}
        let tag=s[pos];pos+=1;if (192..=254).contains(&tag){*used=pos as u64;*marker=u64::from(tag);return true;}
    }
    *used=n as u64;*marker=0;true
}
