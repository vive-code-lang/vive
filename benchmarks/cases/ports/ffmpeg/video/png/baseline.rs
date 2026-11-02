// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::{mem, slice};

#[derive(Clone, Copy)]
struct Range(usize, usize);

impl Range {
    fn open(first: usize, len: usize) -> Option<Self> {
        if len == 0 {
            Some(Self(usize::MAX, 0))
        } else if first == 0 {
            None
        } else {
            Some(Self(first, first.checked_add(len - 1)?))
        }
    }

    fn overlaps(self, other: Self) -> bool {
        self.0 <= other.1 && other.0 <= self.1
    }
}

const SUB: u64 = 1;
const AVERAGE: u64 = 3;
const PAETH: u64 = 4;

#[inline]
fn paeth(a: u8, b: u8, c: u8) -> u8 {
    let lo = a.min(b);
    let hi = a.max(b);
    let pivot = 3 * i16::from(c) - i16::from(a) - i16::from(b);
    if pivot >= i16::from(hi) { lo } else if pivot <= i16::from(lo) { hi } else { c }
}

fn predict_row<const FILTER: u64>(
    src: &[u8], prior: Option<&[u8]>, dst: &mut [u8], bpp: usize, start: usize,
) {
    for i in start..src.len() {
        let left = if i < bpp { 0 } else { dst[i - bpp] };
        let predicted = match FILTER {
            SUB => left,
            AVERAGE => ((u16::from(left) + u16::from(prior.map_or(0, |p| p[i]))) / 2) as u8,
            PAETH => {
                let p = prior.unwrap();
                paeth(left, p[i], if i < bpp { 0 } else { p[i - bpp] })
            }
            _ => unreachable!(),
        };
        dst[i] = src[i].wrapping_add(predicted);
    }
}

fn paeth_pixels<const CHANNELS: usize>(src: &[u8], prior: &[u8], dst: &mut [u8]) {
    let mut left = [0; CHANNELS];
    let mut corner = [0; CHANNELS];
    let pixels = src.chunks_exact(CHANNELS).zip(prior.chunks_exact(CHANNELS))
        .zip(dst.chunks_exact_mut(CHANNELS));
    for ((residual, above), output) in pixels {
        for c in 0..CHANNELS {
            left[c] = residual[c].wrapping_add(paeth(left[c], above[c], corner[c]));
            output[c] = left[c];
            corner[c] = above[c];
        }
    }
    predict_row::<PAETH>(src, Some(prior), dst, CHANNELS, src.len() - src.len() % CHANNELS);
}

fn decode(src: &[u8], prior: Option<&[u8]>, dst: &mut [u8], kind: u64, bpp: usize) {
    match (kind, prior) {
        (0, _) | (2, None) => dst.copy_from_slice(src),
        (2, Some(p)) => {
            for ((out, &value), &up) in dst.iter_mut().zip(src).zip(p) {
                *out = value.wrapping_add(up);
            }
        }
        (SUB, _) | (PAETH, None) => predict_row::<SUB>(src, prior, dst, bpp, 0),
        (AVERAGE, _) => predict_row::<AVERAGE>(src, prior, dst, bpp, 0),
        (PAETH, Some(p)) if bpp == 4 => paeth_pixels::<4>(src, p, dst),
        (PAETH, Some(p)) if bpp == 8 => paeth_pixels::<8>(src, p, dst),
        (PAETH, Some(_)) => predict_row::<PAETH>(src, prior, dst, bpp, 0),
        _ => unreachable!(),
    }
}

#[no_mangle]
pub unsafe extern "C" fn rust_png(
    src: *const u8, n: usize, prior: *const u8, prior_n: usize, dst: *mut u8, cap: usize,
    kind: u64, bpp: u64, written: *mut u64,
) -> bool {
    let (Some(input), Some(previous), Some(output), Some(count)) =
        (Range::open(src as usize, n), Range::open(prior as usize, prior_n),
         Range::open(dst as usize, cap), Range::open(written as usize, mem::size_of::<u64>()))
    else { return false };
    if output.overlaps(input) || output.overlaps(previous) || count.overlaps(input)
        || count.overlaps(previous) || count.overlaps(output) {
        return false;
    }
    if kind > PAETH || !matches!(bpp, 1..=4 | 6 | 8) || (n as u64) < bpp || cap < n
        || (prior_n != 0 && prior_n < n) {
        return false;
    }
    let previous = (prior_n != 0).then(|| slice::from_raw_parts(prior, n));
    decode(slice::from_raw_parts(src, n), previous, slice::from_raw_parts_mut(dst, n), kind, bpp as usize);
    written.write(n as u64);
    true
}
