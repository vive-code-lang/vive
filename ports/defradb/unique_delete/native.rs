unsafe extern "C" {
    fn vive_unique_owner_equal(
        stored: *const u8,
        stored_len: usize,
        owner: *const u8,
        owner_len: usize,
        equal: *mut u64,
    ) -> bool;
}

pub(super) fn evaluate(stored: &[u8], owner: &[u8]) -> (bool, u64) {
    let mut equal = 0;
    // Both slices live through the synchronous call. The result is separate from their storage.
    let ok = unsafe {
        vive_unique_owner_equal(
            stored.as_ptr(), stored.len(), owner.as_ptr(), owner.len(), &mut equal,
        )
    };
    (ok, equal)
}
