#![no_std]

#[no_mangle]
pub unsafe extern "C" fn vive_mask(previous: u64, id: u64, result: *mut u64) -> bool {
    *result = if id < 63 { previous | (1 << id) } else { u64::MAX };
    true
}
