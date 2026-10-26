#![no_std]

#[no_mangle]
pub unsafe extern "C" fn prefix_digest(data: *mut u64, len: usize, out: *mut u64) -> bool {
    if len == 0 { return false }
    let words = unsafe { core::slice::from_raw_parts_mut(data, len) };
    let (count, payload) = words.split_first_mut().unwrap();
    let count = *count as usize;
    let used = count.min(payload.len());
    let slots = &mut payload[..used];
    let mut prefix = 0u64;
    for slot in &mut *slots {
        prefix = prefix.wrapping_add(*slot);
        *slot = prefix;
    }
    if used != count { return false }
    let mut result = 0u64;
    for &word in slots.iter().rev() {
        result = result.wrapping_mul(33) ^ word;
    }
    unsafe { *out = result };
    true
}
