unsafe extern "C" {
    fn vive_vector_link_layout(bytes: *const u8, n: usize, result: *mut u64) -> bool;
}
#[inline]
pub fn evaluate(bytes: &[u8]) -> Option<u64> {
    let mut result = 0;
    // The slice is live across the call and the result is a separate local.
    unsafe { vive_vector_link_layout(bytes.as_ptr(), bytes.len(), &mut result) }.then_some(result)
}
