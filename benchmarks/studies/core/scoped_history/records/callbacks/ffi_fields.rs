unsafe extern "C" {
    fn vive_vector_link_fields(bytes: *const u8, n: usize, layer: *mut u64, id: *mut u64) -> bool;
}
#[inline]
pub fn evaluate(bytes: &[u8]) -> Option<(u64,u64)> {
    let (mut layer,mut id)=(0,0);
    // Each result has independent storage outside the borrowed slice.
    unsafe { vive_vector_link_fields(bytes.as_ptr(),bytes.len(),&mut layer,&mut id) }.then_some((layer,id))
}
