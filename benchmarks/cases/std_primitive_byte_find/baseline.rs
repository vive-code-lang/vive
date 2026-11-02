mod views;

#[no_mangle]
pub unsafe extern "C" fn rust_find_byte(src: *const u8, n: usize, start: usize, value: u64, out: *mut u64) -> bool {
    if !views::admit([views::read(src,n),views::out(out)]) { return false; }
    let hay = views::bytes(src,n);
    let hit = u8::try_from(value).ok().and_then(|needle| hay.get(start..)?.iter().position(|&b| b == needle));
    *out = hit.map_or(n,|offset| start+offset) as u64;
    true
}
