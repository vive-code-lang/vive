// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges {include!("ranges.rs");}
use ranges::{admitted,result};
#[no_mangle]
pub unsafe extern "C" fn rust_video_vflip_view(index:u64,h:u64,sub:u64,origin:u64,stride:u64,low:u64,high:u64,
                                                flipped:*mut u64,pitch:*mut u64)->bool{
    if !admitted([result(flipped),result(pitch)])||h==0||h>i32::MAX as u64||origin<low||origin>high{return false;}
    let mut last=h-1;
    if stride!=0 && matches!(index,1|2){if sub>=64{return false;}last>>=sub;}
    let step=(stride as i64).unsigned_abs();
    let room=if (stride as i64)<0 {origin-low}else{high-origin};
    if step>i32::MAX as u64||last*step>room{return false;}
    *flipped=origin.wrapping_add(last.wrapping_mul(stride));*pitch=stride.wrapping_neg();true
}
