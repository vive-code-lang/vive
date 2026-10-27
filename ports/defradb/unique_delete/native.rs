unsafe extern "C" {
    fn vive_unique_delete(
        observed: u64,
        has_nil: u64,
        stored: *const u8,
        stored_len: usize,
        owner: *const u8,
        owner_len: usize,
        action: *mut u64,
    ) -> bool;
}

pub(super) fn evaluate(observed: bool, has_nil: bool, stored: &[u8], owner: &[u8]) -> (bool, u64) {
    let mut action = 0;
    // Both slices live through the synchronous call. The result is separate from their storage.
    let ok = unsafe {
        vive_unique_delete(
            observed.into(), has_nil.into(),
            stored.as_ptr(), stored.len(), owner.as_ptr(), owner.len(), &mut action,
        )
    };
    (ok, action)
}
