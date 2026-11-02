// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#[no_mangle]
pub unsafe extern "C" fn rust_video_jls_regular_decode(raw:u64,count:u64,bias:u64,near:u64,k:u64,error:*mut u64)->bool{
    let b=bias as i32 as i64;let flip=near==0&&k==0&&b<0&&(-2*b)as u64>=count;
    let x=raw as i32 as i64;let e=if x&1!=0{-(x+1)/2}else{x/2};*error=(if flip{-e-1}else{e})as u64;true
}
