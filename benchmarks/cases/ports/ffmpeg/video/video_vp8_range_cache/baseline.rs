// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges{include!("ranges.rs");}include!("range-control.rs");
#[no_mangle]
pub unsafe extern "C" fn rust_video_vp8_range_cache(src:*const u8,n:usize,p:*const u8,np:usize,dst:*mut u8,nd:usize,next:*mut u64)->bool{
    trace_control(src,n,p,np,dst,nd,next)
}
