use std::slice;

fn affine(src: &[u8], dst: &mut [u8], n: usize, factor: u8, key: u8) -> bool {
    let len = n.min(src.len()).min(dst.len());
    for (out, &x) in dst[..len].iter_mut().zip(&src[..len]) {
        *out = x.wrapping_mul(factor) ^ key;
    }
    len == n
}

#[no_mangle]
pub unsafe extern "C" fn vive_transform(src: *const u8, sn: usize, dst: *mut u8, dn: usize,
                                        n: usize, factor: u64, key: u64) -> bool {
    let (s,d) = (src as usize,dst as usize);
    if sn != 0 && dn != 0 && s < d + dn && d < s + sn { return false; }
    affine(slice::from_raw_parts(src,sn),slice::from_raw_parts_mut(dst,dn),n,factor as u8,key as u8)
}
