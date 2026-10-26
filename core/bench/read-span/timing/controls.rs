// The common C bridge admits the ranges before entering these Rust slice algorithms.
use std::slice;

#[no_mangle]
pub unsafe extern "C" fn host_control(words: *const u64, n: usize, key: u64, out: *mut u64) -> bool {
    let words = if n == 0 { &[] } else { unsafe { slice::from_raw_parts(words, n) } };
    let value = match option_env!("VIVE_WORD_TASK").unwrap() {
        "limit" => {
            let [bounded, limit, offset, row, returned, ..] = *words else { return false };
            if bounded != 0 && returned >= limit { 0 }
            else if row.wrapping_add(1) <= offset { 1 } else { 2 }
        }
        "cursor" => {
            let [populated, state, indexed, count, ..] = *words else { return false };
            if populated == 0 { u64::from(indexed == 0) }
            else if state == 1 { 3 } else if state != 0 { return false }
            else if count == 0 { 3 } else { 2 }
        }
        "upper" => words.partition_point(|&x| x <= key) as u64,
        task => {
            let pos = words.partition_point(|&x| x < key);
            if task == "binary" && words.get(pos) != Some(&key) { return false }
            pos as u64
        }
    };
    unsafe { *out = value };
    true
}
