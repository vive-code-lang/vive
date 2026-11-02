// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod byte_abi;
mod span_admission;
#[no_mangle]
pub unsafe extern "C" fn rust_std_primitive_span_mixed(a: *const u64,n: usize,b: *const u64,m: usize,
    src: *const u8,s: usize,dst: *mut u8,d: usize,mode: u64,first: *mut u64,length: *mut u64) -> bool {
    let (Some(left),Some(right))=(span_admission::words(a,n),span_admission::words(b,m)) else {return false};
    if !span_admission::admits([left,right,(src,s)],[(dst.cast(),d),(first.cast(),8),(length.cast(),8)]) ||
        n==0 || m==0 || s==0 || d==0 { return false }
    *dst=*src;
    if matches!(mode,1|2) { return false }
    *first=(*a).wrapping_add(*b);
    *length=n as u64;
    true
}
