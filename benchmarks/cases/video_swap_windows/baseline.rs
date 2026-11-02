// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges {include!("ranges.rs");}
mod historical {include!("split.rs");}
#[no_mangle]
pub unsafe extern "C" fn rust_video_swap_windows(p:*mut u8,n:usize,width:usize,out:*mut u64)->bool {
    ranges::admitted([ranges::write(p,n),ranges::result(out)]) && historical::rust_swap(p,n,width,out)
}
