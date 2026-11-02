// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges { include!("ranges.rs"); }
use ranges::{admitted, read, write};

#[no_mangle]
pub unsafe extern "C" fn rust_video_bmp_rows(
    prefix: *const u8, prefix_size: usize, suffix: *const u8, suffix_size: usize,
    target: *mut u8, target_size: usize, origin: u64, pitch: u64, suffix_at: u64,
    row: u64, stride: u64, height: u64, big16: u64,
) -> bool {
    if !admitted([read(prefix, prefix_size), read(suffix, suffix_size), write(target, target_size)]) ||
        big16 != 0 || stride == 0 || row > stride || height > target_size as u64 / stride { return false; }
    for y in 0..height {
        let at = origin.wrapping_add(y.wrapping_mul(pitch));
        if at < prefix_size as u64 {
            if row > prefix_size as u64 - at { return false; }
        } else if at < suffix_at || at - suffix_at > suffix_size as u64 ||
            row > suffix_size as u64 - (at - suffix_at) { return false; }
    }
    let output = std::slice::from_raw_parts_mut(target, (height * stride) as usize);
    for (y, dst) in output.chunks_exact_mut(stride as usize).enumerate() {
        let at = origin.wrapping_add((height - 1 - y as u64).wrapping_mul(pitch));
        let src = if at < prefix_size as u64 { prefix.add(at as usize) }
                  else { suffix.add((at - suffix_at) as usize) };
        dst[..row as usize].copy_from_slice(std::slice::from_raw_parts(src, row as usize));
        dst[row as usize..].fill(0);
    }
    true
}
