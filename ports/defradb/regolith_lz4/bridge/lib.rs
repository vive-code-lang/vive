#![no_std]

unsafe extern "C" {
    fn vive_regolith_expand(output: *mut u8, len: usize, start: u64, stop: u64,
                            dest: u64, next: *mut u64) -> bool;
}

/// Returns the next destination cursor. A short view can retain a copied prefix.
pub fn expand_match(output: &mut [u8], start: usize, stop: usize, dest: usize) -> Option<usize> {
    let mut next = 0;
    // The provider borrows this slice for the call. The result is a separate live word.
    let ok = unsafe {
        vive_regolith_expand(output.as_mut_ptr(), output.len(), start as u64, stop as u64,
                             dest as u64, &mut next)
    };
    ok.then_some(next as usize)
}
