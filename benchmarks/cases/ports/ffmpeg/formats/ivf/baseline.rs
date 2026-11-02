use std::mem::size_of;

fn overlaps(first: usize, last: usize, other_first: usize, other_last: usize) -> bool {
    first <= other_last && other_first <= last
}

#[no_mangle]
pub unsafe extern "C" fn rust_ivf(
    src: *const u8, length: usize, size: *mut u64, pts: *mut u64,
) -> bool {
    if length < 12 || src.is_null() || size.is_null() || pts.is_null() {
        return false;
    }
    let input = src as usize;
    let size_address = size as usize;
    let pts_address = pts as usize;
    let Some(input_last) = input.checked_add(length - 1) else { return false };
    let Some(size_last) = size_address.checked_add(size_of::<u64>() - 1) else { return false };
    let Some(pts_last) = pts_address.checked_add(size_of::<u64>() - 1) else { return false };
    if overlaps(input, input_last, size_address, size_last)
        || overlaps(input, input_last, pts_address, pts_last)
        || overlaps(size_address, size_last, pts_address, pts_last)
    {
        return false;
    }

    let size_field = u32::from_le(src.cast::<u32>().read_unaligned());
    let pts_field = u64::from_le(src.add(4).cast::<u64>().read_unaligned());
    size.write(u64::from(size_field));
    pts.write(pts_field);
    true
}
