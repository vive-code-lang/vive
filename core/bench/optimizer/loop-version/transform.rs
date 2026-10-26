use std::slice;

#[no_mangle]
pub unsafe extern "C" fn transform(dst: *mut u64, d: usize, src: *const u64, s: usize,
                                   request: u64, out: *mut [u64; 3]) -> bool {
    let dst = if d == 0 { &mut [] } else { slice::from_raw_parts_mut(dst, d) };
    let src = if s == 0 { &[] } else { slice::from_raw_parts(src, s) };
    let stop = (request as usize).min(d).min(s);
    let mix = |v: u64| v.wrapping_mul(3).wrapping_add(7);
    for (to, &from) in dst[..stop].iter_mut().zip(&src[..stop]) { *to = mix(from); }
    let mut last = dst[..stop].last().copied().unwrap_or(0);
    let reason = if stop == request as usize { 0 } else if stop == s { 1 } else {
        last = mix(src[stop]);
        2
    };
    *out = [stop as u64, reason, last];
    reason == 0
}
