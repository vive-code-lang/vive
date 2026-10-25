#![no_std]

#[no_mangle]
pub unsafe extern "C" fn walk(data: *mut u64, length: usize, short_case: bool,
                              final_cursor: *mut u64, final_digest: *mut u64) -> bool {
    // The caller owns the initialized buffer and both output words for this call.
    let table = unsafe { core::slice::from_raw_parts_mut(data, length) };
    let mut successor = 1u64;
    for i in 0..4096 {
        let Some(slot) = table.get_mut(i) else { return false };
        *slot = successor;
        successor += 5;
        if successor >= 4096 { successor -= 4096; }
    }

    let mut cursor = if short_case { 17 } else { 197 };
    let mut remaining = if short_case { 8191 } else { 4194303 };
    let mut digest = 0u64;
    loop {
        let Some(&next) = table.get(cursor as usize) else { return false };
        cursor = next;
        digest = digest.wrapping_mul(33).wrapping_add(cursor);
        remaining -= 1;
        if remaining == 0 { break }
    }
    unsafe { *final_cursor = cursor; *final_digest = digest; }
    true
}
