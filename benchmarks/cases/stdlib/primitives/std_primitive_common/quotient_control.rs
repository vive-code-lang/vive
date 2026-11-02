#[no_mangle]
pub extern "C" fn rust_limited(n: u64, d: u64, factor: u64, side: u64, out: &mut u64) -> bool {
    *out = if side != 0 {u64::from(factor < 9)} else {n.checked_div(d).map_or(77,|q| u64::from(factor < q))};
    true
}
#[no_mangle]
pub extern "C" fn rust_record(n: u64, side: u64, supplied: u64, marker: u64, out: &mut u64) -> bool {
    if (if side == 0 {n%36} else {marker}) != 0 { return false; }
    *out = if side == 0 {n/36} else {supplied};
    true
}
#[no_mangle]
pub extern "C" fn rust_dead(n: u64, d: u64, mode: u64, out: &mut u64) -> bool {
    if d == 0 { return false; }
    *out = match mode {0 => n/d, 1 => n%d, _ => 37};
    true
}
