fn valid(p: usize, n: usize) -> bool {
    n == 0 || p != 0 && n - 1 <= usize::MAX - p
}

fn overlaps(a: usize, n: usize, b: usize, m: usize) -> bool {
    n != 0 && m != 0 && if a <= b { b - a < n } else { a - b < m }
}

#[no_mangle]
pub unsafe extern "C" fn vive_entry(src: *const u8, n: usize, dst: *mut u8, m: usize, result: *mut u64) -> bool {
    let (a, b, r) = (src as usize, dst as usize, result as usize);
    if !valid(r, 8) || !valid(a, n) || !valid(b, m) ||
       overlaps(a, n, r, 8) || overlaps(a, n, b, m) || overlaps(b, m, r, 8) {
        return false;
    }
    let whole = n & !7;
    let copied = if m < whole { m & !7 } else { n.min(m) };
    if copied != 0 {
        std::ptr::copy_nonoverlapping(src, dst, copied);
    }
    if n > m {
        return false;
    }
    *result = n as u64;
    true
}
