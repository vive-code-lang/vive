fn valid(p: usize, n: usize) -> bool {
    n == 0 || p != 0 && n - 1 <= usize::MAX - p
}

fn decode(bytes: &[u8], pos: u64, maximum: u64) -> Option<u64> {
    let first = (pos >> 3) as usize;
    if pos == u64::MAX || first >= bytes.len() {
        return None;
    }
    let last = pos + maximum.min(u64::MAX - 1 - pos);
    let end = ((last >> 3) as usize).min(bytes.len() - 1);
    let found = |i: usize, zeros: u32| {
        let bit = (i as u64) * 8 + u64::from(zeros);
        (bit <= last).then(|| bit - pos)
    };
    let head = bytes[first] & (255 >> (pos & 7));
    if head != 0 {
        return found(first, head.leading_zeros());
    }
    let mut i = first + 1;
    let blocks = bytes.get(i..=end).unwrap_or_default().chunks_exact(8);
    let tail = blocks.remainder();
    for block in blocks {
        let word = u64::from_be_bytes(block.try_into().unwrap());
        if word != 0 {
            return found(i, word.leading_zeros());
        }
        i += 8;
    }
    for &b in tail {
        if b != 0 {
            return found(i, b.leading_zeros());
        }
        i += 1;
    }
    None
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
