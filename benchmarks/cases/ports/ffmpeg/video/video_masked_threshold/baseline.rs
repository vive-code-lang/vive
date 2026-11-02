// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
include!("row.rs");

fn threshold<const W: usize, const BIG: bool>(src: &[u8], reference: &[u8], dst: &mut [u8],
                                               difference: bool, cutoff: u64) {
    for ((value, other), out) in src.chunks_exact(W).zip(reference.chunks_exact(W))
            .zip(dst.chunks_exact_mut(W)) {
        let value = sample::<W, BIG>(value);
        let other = sample::<W, BIG>(other);
        let value = if difference { value.min(other.saturating_sub(cutoff)) }
                    else if value.abs_diff(other) > cutoff { other } else { value };
        store::<W, BIG>(out, value);
    }
}

#[no_mangle]
pub unsafe extern "C" fn rust_video_masked_threshold(src: *const u8, a: usize, reference: *const u8,
        b: usize, dst: *mut u8, size: usize, step: u64, big: u64, mode: u64, cutoff: u64) -> bool {
    if !admitted([read(src, a), read(reference, b), write(dst, size)]) { return false; }
    let width = if step == 1 { 1 } else { 2 };
    let end = size.min(a).min(b) / width * width;
    if end > 0 {
        let src = std::slice::from_raw_parts(src, end);
        let reference = std::slice::from_raw_parts(reference, end);
        let dst = std::slice::from_raw_parts_mut(dst, end);
        match (width, big != 0) {
            (1, _) => threshold::<1, false>(src, reference, dst, mode != 0, cutoff),
            (_, true) => threshold::<2, true>(src, reference, dst, mode != 0, cutoff),
            _ => threshold::<2, false>(src, reference, dst, mode != 0, cutoff),
        }
    }
    end == size
}
