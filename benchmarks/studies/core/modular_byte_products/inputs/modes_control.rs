use std::{cmp::min, slice};

fn map<F: Fn(u8) -> u8>(src: &[u8], dst: &mut [u8], n: usize, op: F) -> bool {
    let length = min(n, min(src.len(), dst.len()));
    for (to, from) in dst[..length].iter_mut().zip(&src[..length]) {
        *to = op(*from);
    }
    length == n
}

#[no_mangle]
pub unsafe extern "C" fn vive_transform(src: *const u8, sn: usize, dst: *mut u8, dn: usize,
                                        n: usize, kind: u64, key: u64) -> bool {
    let (s, d) = (src as usize, dst as usize);
    if sn != 0 && dn != 0 && s < d + dn && d < s + sn { return false; }
    let src = slice::from_raw_parts(src, sn);
    let dst = slice::from_raw_parts_mut(dst, dn);
    let key = key as u8;
    match kind {
        0 => map(src, dst, n, |x| x ^ key),
        1 => map(src, dst, n, |x| x.wrapping_add(key)),
        _ => map(src, dst, n, |x| x.wrapping_mul(kind as u8) ^ key),
    }
}
