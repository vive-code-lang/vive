use std::{slice, str};

#[no_mangle]
#[inline(never)]
pub fn range_loop(text: &str, rounds: u64) -> u64 {
    let mut h = 17_u64;
    for i in 0..rounds {
        let lo = (i & 63) as usize;
        let mid = ((i.wrapping_mul(7).wrapping_add(3)) & 63) as usize;
        h = h.wrapping_mul(33);
        if let Some(part) = text.get(lo..) {
            h = h.wrapping_add(1).wrapping_mul(33);
            if let Some((left, right)) = part.split_at_checked(mid) {
                h = h.wrapping_add(1).wrapping_mul(33).wrapping_add(right.len() as u64)
                    .wrapping_mul(33).wrapping_add(left.len() as u64);
            }
        }
    }
    h
}

#[no_mangle]
pub unsafe extern "C" fn vive_ranges(p: *const u8, n: usize, rounds: u64, out: *mut u64) -> bool {
    let data = if n == 0 { &[] } else { slice::from_raw_parts(p,n) };
    let Ok(checked) = str::from_utf8(data) else { return false };
    #[cfg(borrowed_input)]
    out.write(range_loop(checked,rounds));
    #[cfg(not(borrowed_input))]
    {
        let text = checked.to_owned();
        out.write(range_loop(&text,rounds));
    }
    true
}
