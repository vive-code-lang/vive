// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#[no_mangle]
pub unsafe extern "C" fn rust_video_jls_golomb(count:u64,sum:u64,run:u64,k:*mut u64)->bool {
    if count==0 || count>i32::MAX as u64 || sum>i32::MAX as u64 || run>1 {return false;}
    let target=sum+run*(count/2);
    if target>i32::MAX as u64 {return false;}
    *k=if target<=count {0} else {
        let shift=count.leading_zeros()-target.leading_zeros();
        u64::from(shift)+u64::from(count<<shift<target)
    };
    true
}
