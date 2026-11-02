// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges;
use ranges::*;
fn delta(coefficient: i64, chroma: u8) -> i32 {
    let table = (coefficient * 65536 + 32768) / 76309;
    ((table * i64::from(chroma) >> 16) - (table >> 9)) as i32
}
fn rgb(value: i32) -> u8 {
    ((value * 76309 + 76309 * 326 - 26214400 + 32768) >> 16).clamp(0, 255) as u8
}
fn forward(input: &[u8], output: &mut [u8]) {
    let (y, chroma) = input.split_at(192);
    let (u, v) = chroma.split_at(48);
    for (i, pixel) in output.chunks_exact_mut(4).enumerate() {
        let c = (i / 32) * 8 + (i % 16) / 2;
        let luma = i32::from(y[i]);
        pixel.copy_from_slice(&[rgb(luma + delta(104597, v[c])), rgb(luma + delta(-25675, u[c]) + delta(-53279, v[c])),
            rgb(luma + delta(132201, u[c])), 255]);
    }
}
fn inverse(input: &[u8], output: &mut [u8]) {
    let (luma, chroma) = output.split_at_mut(192);
    let (u, v) = chroma.split_at_mut(48);
    for y in (0..12).step_by(2) {
        for x in (0..16).step_by(2) {
            let (mut r, mut g, mut b) = (0, 0, 0);
            for dy in 0..2 {
                for dx in 0..2 {
                    let i = 16 * (y + dy) + x + dx;
                    let (pb, pg, pr) = (i32::from(input[3 * i]), i32::from(input[3 * i + 1]), i32::from(input[3 * i + 2]));
                    r += pr; g += pg; b += pb;
                    luma[i] = (((8414 * pr + 16519 * pg + 3208 * pb) >> 15) + 16) as u8;
                }
            }
            r >>= 2; g >>= 2; b >>= 2;
            let c = y / 2 * 8 + x / 2;
            u[c] = (((-4865 * r - 9528 * g + 14392 * b) >> 15) + 128) as u8;
            v[c] = (((14392 * r - 12061 * g - 2332 * b) >> 15) + 128) as u8;
        }
    }
}
#[no_mangle]
pub unsafe extern "C" fn rust_video_swscale_planar(src: *const u8, n: usize, dst: *mut u8, cap: usize, mode: u64, written: *mut u64) -> bool {
    let (ins, outs) = if mode == 0 { (288, 768) } else { (576, 288) };
    if !admitted([read(src, n), write(dst, cap), result(written)]) || mode > 1 || n < ins || cap < outs { return false; }
    let input = std::slice::from_raw_parts(src, ins);
    let output = std::slice::from_raw_parts_mut(dst, outs);
    if mode == 0 { forward(input, output); } else { inverse(input, output); }
    *written = outs as u64;
    true
}
