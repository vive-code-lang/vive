// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges{include!("ranges.rs");}use ranges::{admitted,result};
#[no_mangle]
pub unsafe extern "C" fn rust_video_jls_regular_encode(residual:u64,range:u64,count:u64,bias:u64,near:u64,k:u64,error:*mut u64,code:*mut u64)->bool{
    let b=bias as i32 as i64;let flip=near==0&&k==0&&b<0&&(-2*b)as u64>=count;
    if !admitted([result(error),result(code)])||!(1..=65536).contains(&range){return false;}
    let mut e=residual as i32 as i64;if e<0{e+=range as i64;}if e<0||e as u64>=range{return false;}
    if e as u64>=(range+1)/2{e-=range as i64;}
    *error=e as u64;*code=(if e<0{-2*e-1-i64::from(flip)}else{2*e+i64::from(flip)})as u64;true
}
