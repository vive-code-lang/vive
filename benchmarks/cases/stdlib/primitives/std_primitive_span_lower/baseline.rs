// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod byte_abi;
mod span_admission;
use span_admission::{words,admits};

unsafe fn find<const UPPER: bool,const EXACT: bool>(p: *const u64, n: usize, key: u64, out: *mut u64) -> bool {
    let Some(data) = words(p,n) else { return false };
    if !admits([data],[(out.cast(),8)]) { return false }
    let slice = if n == 0 { &[] } else { std::slice::from_raw_parts(p,n) };
    let pos = slice.partition_point(|&value| if UPPER { value <= key } else { value < key });
    if EXACT && slice.get(pos) != Some(&key) { return false }
    *out=pos as u64;
    true
}
#[no_mangle]
pub unsafe extern "C" fn rust_span_lower(p: *const u64,n: usize,key: u64,out: *mut u64) -> bool { find::<false,false>(p,n,key,out) }
#[no_mangle]
pub unsafe extern "C" fn rust_span_upper(p: *const u64,n: usize,key: u64,out: *mut u64) -> bool { find::<true,false>(p,n,key,out) }
#[no_mangle]
pub unsafe extern "C" fn rust_span_binary(p: *const u64,n: usize,key: u64,out: *mut u64) -> bool { find::<false,true>(p,n,key,out) }
