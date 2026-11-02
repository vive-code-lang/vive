mod views;

#[no_mangle]
pub unsafe extern "C" fn rust_field(src: *const u8, n: usize, pos: u64, limit: u64, width: u64,
                                    mode: u64, value: *mut u64, next: *mut u64) -> bool {
    if !views::admit([views::read(src,n),views::out(value),views::out(next)]) { return false; }
    let Some(bits) = (n as u64).checked_mul(8) else { return false; };
    if pos > bits { return false; }
    let bytes = views::bytes(src,n);
    if mode == 3 {
        let mut cursor = pos;
        while cursor < bits && bytes[(cursor/8) as usize]>>(cursor%8)&1 != 0 { cursor += 1; }
        if cursor == bits || cursor-pos > width { return false; }
        *value = cursor-pos; *next = cursor+1; return true;
    }
    if width > 64 || width > bits-pos || (mode == 0 && (pos > limit || width > limit-pos)) { return false; }
    let little = mode == 2;
    let mut result = 0;
    if width > 0 && width <= 64-pos%8 && n-(pos/8) as usize >= 8 {
        let octets = bytes[(pos/8) as usize..][..8].try_into().unwrap();
        let word = if little {u64::from_le_bytes(octets)} else {u64::from_be_bytes(octets)};
        let mask = u64::MAX >> (64-width);
        result = word>>(if little {pos%8} else {64-pos%8-width}) & mask;
    } else {
        let mut used = 0;
        while used < width {
            let at = pos+used; let offset = at%8; let take = (8-offset).min(width-used);
            let part = u64::from(bytes[(at/8) as usize] >> (if little {offset} else {8-offset-take})) & ((1<<take)-1);
            result = if little {result | part<<used} else {result<<take | part};
            used += take;
        }
    }
    if mode == 1 && width > 0 { result = ((result<<(64-width)) as i64>>(64-width)) as u64; }
    *value = result; *next = pos+width; true
}
