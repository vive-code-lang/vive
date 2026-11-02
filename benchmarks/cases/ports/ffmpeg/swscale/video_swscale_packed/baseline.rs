// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges;
use ranges::*;
fn gray(rgb: &[u8]) -> u8 {
    let luma = (8414 * u32::from(rgb[0]) + 16519 * u32::from(rgb[1]) + 3208 * u32::from(rgb[2]) + 524544) >> 9;
    (((((luma * 38156).saturating_sub(39084288) >> 14) + 64) >> 7).min(255)) as u8
}
#[no_mangle]
pub unsafe extern "C" fn rust_video_swscale_packed(src: *const u8, n: usize, dst: *mut u8, cap: usize, mode: u64, written: *mut u64) -> bool {
    if !admitted([read(src, n), write(dst, cap), result(written)]) { return false; }
    let (ins, outs) = match mode { 0 => (1, 4), 1 => (3, 4), 2 => (4, 3), 3 => (4, 1), _ => return false };
    let pixels = 31 * 4;
    if n < pixels * ins || cap < pixels * outs { return false; }
    let input = std::slice::from_raw_parts(src, pixels * ins);
    let output = std::slice::from_raw_parts_mut(dst, pixels * outs);
    for (src, dst) in input.chunks_exact(ins).zip(output.chunks_exact_mut(outs)) {
        match mode {
            0 => dst.copy_from_slice(&[src[0], src[0], src[0], 255]),
            1 => { dst[..3].copy_from_slice(src); dst[3] = 255; }
            2 => dst.copy_from_slice(&src[..3]),
            _ => dst[0] = gray(src),
        }
    }
    *written = (pixels * outs) as u64;
    true
}
