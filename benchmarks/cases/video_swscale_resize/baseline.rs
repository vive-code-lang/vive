// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges;
use ranges::*;
fn point(x: usize, source: usize, dest: usize) -> usize {
    let step = ((source << 16) + dest / 2) / dest;
    ((x * step + step / 2) >> 16).min(source - 1)
}
fn filter_gray<const T: usize>(input: &[u8], output: &mut [u8], weights: [i32; T]) {
    let plan: Vec<[usize; T]> = (0..16).map(|x| std::array::from_fn(|j| {
        (2 * x - T as i32 / 2 + 1 + j as i32).clamp(0, 31) as usize
    })).collect();
    let mut mid = Vec::with_capacity(16 * 4);
    for row in input.chunks_exact(32) {
        for indexes in &plan {
            let sum = indexes.iter().zip(weights).map(|(&i, w)| w * i32::from(row[i])).sum::<i32>();
            mid.push((sum >> 7).min(32767));
        }
    }
    for (value, out) in mid.into_iter().zip(output) { *out = ((value + 64) >> 7).clamp(0, 255) as u8; }
}
#[no_mangle]
pub unsafe extern "C" fn rust_video_swscale_resize(src: *const u8, n: usize, dst: *mut u8, cap: usize, mode: u64, written: *mut u64) -> bool {
    if !admitted([read(src, n), write(dst, cap), result(written)]) || mode > 3 { return false; }
    let bpp = if mode == 1 { 4 } else { 1 };
    let (ins, outs) = if mode < 2 { (32 * 11 * bpp, 17 * 9 * bpp) } else { (32 * 4, 16 * 4) };
    if n < ins || cap < outs { return false; }
    let input = std::slice::from_raw_parts(src, ins);
    let output = std::slice::from_raw_parts_mut(dst, outs);
    match mode {
        0 | 1 => {
            for (i, pixel) in output.chunks_exact_mut(bpp).enumerate() {
                let pos = (point(i / 17, 11, 9) * 32 + point(i % 17, 32, 17)) * bpp;
                pixel.copy_from_slice(&input[pos..pos + bpp]);
                if bpp == 4 && (128..255).contains(&pixel[3]) { pixel[3] += 1; }
            }
        }
        2 => filter_gray(input, output, [2048, 6144, 6144, 2048]),
        _ => filter_gray(input, output, [-230, -692, 1972, 7142, 7142, 1972, -692, -230]),
    }
    *written = outs as u64;
    true
}
