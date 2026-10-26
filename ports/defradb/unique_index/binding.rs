unsafe extern "C" {
    fn vive_byte_compare(
        left: *const u8,
        left_len: usize,
        right: *const u8,
        right_len: usize,
        order: *mut u64,
    ) -> bool;
}

pub(super) fn incoming_precedes_holder(incoming: &str, holder: &str) -> bool {
    let left = incoming.as_bytes();
    let right = holder.as_bytes();
    let mut order = 0;
    // The export borrows both slices for this call and writes the separate output on success.
    let ok = unsafe {
        vive_byte_compare(left.as_ptr(), left.len(), right.as_ptr(), right.len(), &mut order)
    };
    if ok { order == 0 } else { incoming < holder }
}
