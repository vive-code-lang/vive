fn valid(p: usize, n: usize) -> bool {
    n == 0 || p != 0 && n - 1 <= usize::MAX - p
}

fn decode(bytes: &[u8], mut pos: u64, maximum: u64) -> Option<u64> {
    let mut count = 0;
    loop {
        let used = (pos & 7) as u32;
        let byte = *bytes.get((pos >> 3) as usize)? & (255 >> used);
        let zeros = (byte.leading_zeros() - used) as u64;
        if zeros > maximum - count {
            return None;
        }
        pos = pos.checked_add(zeros)?;
        count += zeros;
        if byte != 0 {
            pos.checked_add(1)?;
            return Some(count);
        }
    }
}

#[no_mangle]
pub unsafe extern "C" fn vive_entry(p: *const u8, n: usize, pos: u64, maximum: u64, out: *mut u64) -> bool {
    let (src, dst) = (p as usize, out as usize);
    if !valid(src, n) || !valid(dst, 8) || n == 0 {
        return false;
    }
    if (src <= dst && dst - src < n) || (src > dst && src - dst < 8) {
        return false;
    }
    if let Some(value) = decode(std::slice::from_raw_parts(p, n), pos, maximum) {
        *out = value;
        true
    } else {
        false
    }
}
