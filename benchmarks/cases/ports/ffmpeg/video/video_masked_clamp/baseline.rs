// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
include!("row.rs");

fn clamp<const W: usize, const BIG: bool>(base: &[u8], dark: &[u8], bright: &[u8],
                                          dst: &mut [u8], limits: u64) {
    let (under, over) = (limits >> 16, limits & 65535);
    for (((value, lower), upper), output) in base.chunks_exact(W).zip(dark.chunks_exact(W))
            .zip(bright.chunks_exact(W)).zip(dst.chunks_exact_mut(W)) {
        let value = sample::<W, BIG>(value);
        let lower = sample::<W, BIG>(lower).saturating_sub(under);
        let upper = sample::<W, BIG>(upper) + over;
        store::<W, BIG>(output, value.max(lower).min(upper));
    }
}

#[no_mangle]
pub unsafe extern "C" fn rust_video_masked_clamp(base: *const u8, a: usize, dark: *const u8,
        b: usize, bright: *const u8, c: usize, dst: *mut u8, size: usize,
        step: u64, big: u64, limits: u64) -> bool {
    if !admitted([read(base, a), read(dark, b), read(bright, c), write(dst, size)]) { return false; }
    let width = if step == 1 { 1 } else { 2 };
    let end = size.min(a).min(b).min(c) / width * width;
    if end > 0 {
        let base = std::slice::from_raw_parts(base, end);
        let dark = std::slice::from_raw_parts(dark, end);
        let bright = std::slice::from_raw_parts(bright, end);
        let dst = std::slice::from_raw_parts_mut(dst, end);
        match (width, big != 0) {
            (1, _) => clamp::<1, false>(base, dark, bright, dst, limits),
            (_, true) => clamp::<2, true>(base, dark, bright, dst, limits),
            _ => clamp::<2, false>(base, dark, bright, dst, limits),
        }
    }
    end == size
}
