use std::slice;

#[repr(C)]
pub struct Source { data: *const u8, len: usize }
#[repr(C)]
pub struct Destination { data: *mut u8, len: usize }

// The identical C entry for all four arms admits the byte ranges and count slot.
#[no_mangle]
pub unsafe extern "C" fn checked_body(src: &Source, dst: &Destination, count: &mut u64) -> bool {
    if src.len > dst.len { return false; }
    if src.len != 0 {
        let source = unsafe { slice::from_raw_parts(src.data, src.len) };
        let target = unsafe { slice::from_raw_parts_mut(dst.data, src.len) };
        target.copy_from_slice(source);
    }
    *count = src.len as u64;
    true
}
