mod views;

#[no_mangle]
pub unsafe extern "C" fn rust_rotate(x: u64, n: u64, far: u64, mode: u64, a: *mut u64,
                                     count: *mut u64, b: *mut u64, merged: *mut u64, result: *mut u64) -> bool {
    if !views::admit([views::out(a),views::out(count),views::out(b),views::out(merged),views::out(result)]) { return false; }
    let (source,amount) = if far == 0 {(x&u64::from(u32::MAX),n&31)} else {(x,33+(n&15))};
    *a = if mode == 0 {source.wrapping_shl(amount as u32)} else {source};
    *count = 32u64.wrapping_sub(amount); *b = source.wrapping_shr(*count as u32);
    *merged = *a|*b; *result = *merged&u64::from(u32::MAX);
    true
}
