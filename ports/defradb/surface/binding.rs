#[cfg(not(target_pointer_width = "64"))]
compile_error!("requires 64-bit target");

pub trait Host {}

unsafe extern "C" {
    fn vive_array_compatible(
        expected: u64,
        nullable_elements: u64,
        actual: u64,
        wrapped: u64,
        empty: u64,
        output: *mut u64,
    ) -> bool;
}

#[inline]
pub fn evaluate<'call, H: Host>(
    expected: u64,
    nullable_elements: u64,
    actual: u64,
    wrapped: u64,
    empty: u64,
) -> (bool, bool) {
    let mut output = 0;
    // The direct Values export writes output only on success.
    let status = unsafe {
        vive_array_compatible(expected, nullable_elements, actual, wrapped, empty, &mut output)
    };
    (status, output != 0)
}
