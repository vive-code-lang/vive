use std::slice;

fn product(a: &[u8], b: &[u8], out: &mut [u8], n: usize) -> bool {
    let end = n.min(a.len()).min(b.len()).min(out.len());
    for ((x, y), dst) in a[..end].iter().zip(&b[..end]).zip(&mut out[..end]) {
        let Some(value) = x.checked_mul(*y) else { return false };
        *dst = value;
    }
    end == n
}

#[no_mangle]
pub unsafe extern "C" fn vive_checked(a: *const u8, an: usize, b: *const u8, bn: usize,
    dst: *mut u8, dn: usize, n: usize) -> bool {
    let d = dst as usize;
    let overlaps = |p: usize, len| len != 0 && dn != 0 && p < d + dn && d < p + len;
    if overlaps(a as usize, an) || overlaps(b as usize, bn) { return false; }
    product(slice::from_raw_parts(a,an), slice::from_raw_parts(b,bn), slice::from_raw_parts_mut(dst,dn), n)
}
