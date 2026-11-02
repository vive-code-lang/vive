#![no_std]

fn locate(origin: u64, capacity: u64, stride: u64, y: u64, x: u64, width: u64) -> Option<u64> {
    if origin > capacity || width > capacity {
        return None;
    }
    let negative_stride = stride >> 63 != 0;
    let negative_y = y >> 63 != 0;
    let reverse = negative_stride != negative_y;
    let magnitude = if negative_stride { stride.wrapping_neg() } else { stride };
    let rows = if negative_y { y.wrapping_neg() } else { y };
    let travel = u128::from(magnitude) * u128::from(rows);
    let start = u128::from(origin) + u128::from(x);
    let offset = if reverse { start.checked_sub(travel)? } else { start + travel };
    (offset <= u128::from(capacity - width)).then_some(offset as u64)
}

#[no_mangle]
pub unsafe extern "C" fn vive_byte_row_offset(
    origin: u64, capacity: u64, stride: u64, y: u64, x: u64, width: u64, out: *mut u64,
) -> bool {
    if let Some(offset) = locate(origin, capacity, stride, y, x, width) {
        *out = offset;
        true
    } else {
        false
    }
}

#[no_mangle]
pub unsafe extern "C" fn vive_smacker_full_offset(
    origin: u64, capacity: u64, stride: u64, y: u64, x: u64, out: *mut u64,
) -> bool {
    if stride.wrapping_add(0x8000_0000) > u64::from(u32::MAX)
        || y > i32::MAX as u64 || x > i32::MAX as u64 {
        return false;
    }
    vive_byte_row_offset(origin, capacity, stride, y, x, 4, out)
}
