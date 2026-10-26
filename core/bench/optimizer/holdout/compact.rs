use std::alloc::{alloc_zeroed, Layout};
use std::ptr::NonNull;

extern "C" {
    static holdout_allocations_denied: bool;
    fn holdout_copy_for_vec(dest: *mut u64, words: *const u64, len: usize);
}

#[no_mangle]
pub unsafe extern "C" fn rust_compact(words: *const u64, len: usize, out: *mut u64) -> bool {
    if out.is_null() || words.is_null() || len == 0 || holdout_allocations_denied {
        return false;
    }
    let Ok(layout) = Layout::array::<u64>(len) else { return false };
    let Some(ptr) = NonNull::new(alloc_zeroed(layout).cast::<u64>()) else { return false };
    // The global allocator supplied exactly len initialized u64s. Vec owns
    // the allocation and drops it on both success and a malformed count.
    let mut copy = Vec::from_raw_parts(ptr.as_ptr(), len, len);
    holdout_copy_for_vec(copy.as_mut_ptr(), words, len);
    let n = copy.pop().unwrap();
    if n > copy.len() as u64 { return false }
    copy.truncate(n as usize);
    copy.dedup();
    let digest = copy.iter().rev().fold(copy.len() as u64, |acc, &word| acc.wrapping_mul(33) ^ word);
    *out = digest;
    true
}
