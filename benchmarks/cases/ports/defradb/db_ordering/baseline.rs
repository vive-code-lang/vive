// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::ffi::c_void;

extern "C" {
    fn db_ordering_copy(source: *const u64, count: usize) -> *mut u64;
    fn free(p: *mut c_void);
}

fn ordering(words: &[u64]) -> Option<u64> {
    let fields = words[0];
    if fields == 0 || fields > words[1] { return Some(0) }
    let mut differences = 0;
    let mut order = 2u64;
    let mut index = 2u64.wrapping_add(fields.wrapping_mul(3));
    for _ in 0..fields {
        if *words.get(order as usize)? != 1 { return Some(0) }
        if words.get(order.wrapping_add(1) as usize)? != words.get(index as usize)? { return Some(0) }
        differences += u64::from(words.get(order.wrapping_add(2) as usize)? !=
                                 words.get(index.wrapping_add(1) as usize)?);
        order = order.wrapping_add(3);
        index = index.wrapping_add(2);
    }
    Some(if differences == 0 { 1 } else if differences == fields { 2 } else { 0 })
}

#[no_mangle]
pub unsafe extern "C" fn rust_db_ordering(data: *const u64, count: usize, out: *mut u64) -> bool {
    if out.is_null() { return false }
    let copy = db_ordering_copy(data, count);
    if copy.is_null() { return false }
    let verdict = ordering(std::slice::from_raw_parts(copy, count));
    free(copy.cast());
    if let Some(value) = verdict { *out = value; true } else { false }
}

#[cfg(vive_bench_workspace)]
#[no_mangle]
pub unsafe extern "C" fn rust_ordering_words(words: *const u64, count: usize, out: *mut u64) -> bool {
    if let Some(value) = ordering(std::slice::from_raw_parts(words, count)) {
        *out = value;
        true
    } else {
        false
    }
}
