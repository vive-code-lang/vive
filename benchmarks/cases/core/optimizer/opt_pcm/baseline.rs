fn valid(p: usize, n: usize) -> bool {
    n == 0 || p != 0 && n - 1 <= usize::MAX - p
}
fn overlaps(a: usize, n: usize, b: usize, m: usize) -> bool {
    n != 0 && m != 0 && if a <= b { b - a < n } else { a - b < m }
}
fn reverse<const W: usize>(src: &[u8], dst: &mut [u8]) {
    for (a, b) in src.as_chunks::<W>().0.iter().zip(dst.as_chunks_mut::<W>().0) {
        for j in 0..W { b[j] = a[W - 1 - j]; }
    }
}

#[no_mangle]
pub unsafe extern "C" fn vive_entry(src: *const u8, n: usize, dst: *mut u8, m: usize,
                                    bits: u64, result: *mut u64) -> bool {
    let (a, b, r) = (src as usize, dst as usize, result as usize);
    if !valid(r,8) || !valid(a,n) || !valid(b,m) || overlaps(a,n,r,8) ||
        overlaps(b,m,r,8) || overlaps(a,n,b,m) || n > m { return false; }
    if !matches!(bits, 8 | 16 | 24 | 32) { return false; }
    if n != 0 {
        // Rust slices describe one live allocation; n bytes must fit in isize.
        if n > isize::MAX as usize { return false; }
        let src = std::slice::from_raw_parts(src,n);
        let dst = std::slice::from_raw_parts_mut(dst,n);
        match bits {
            8 => dst.copy_from_slice(src),
            16 if n % 2 == 0 => reverse::<2>(src,dst),
            24 if n % 3 == 0 => reverse::<3>(src,dst),
            32 if n % 4 == 0 => reverse::<4>(src,dst),
            _ => return false,
        }
    }
    *result = n as u64;
    true
}
