mod collection_history;
#[path = "../owned-collections/word_hash.rs"]
mod word_hash;

use std::hash::BuildHasherDefault;
use std::slice;

#[no_mangle]
pub unsafe extern "C" fn vive_octet_collections(
    keys: *const u8, len: usize, queries: *const u8, count: usize,
    out: *mut u8, cap: usize, written: *mut u64,
) -> bool {
    let size = collection_history::fill(
        slice::from_raw_parts(keys, len), slice::from_raw_parts(queries, count),
        slice::from_raw_parts_mut(out, cap), BuildHasherDefault::<word_hash::WordHash>::default(),
    );
    *written = size as u64;
    true
}
