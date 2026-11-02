#![no_std]

#[no_mangle]
pub unsafe extern "C" fn vive_wv_file_packet_prefix(header: *const u8, length: usize,
                                                    destination: *mut u8, capacity: usize,
                                                    payload: u64) -> bool {
    if length != 32 || capacity < 32 || payload > (capacity - 32) as u64 ||
        header.is_null() || destination.is_null() {
        return false;
    }
    let Some(last_header) = (header as usize).checked_add(31) else { return false };
    let Some(last_destination) = (destination as usize).checked_add(capacity - 1) else { return false };
    if header as usize <= last_destination && destination as usize <= last_header {
        return false;
    }
    core::ptr::copy_nonoverlapping(header, destination, 32);
    true
}
