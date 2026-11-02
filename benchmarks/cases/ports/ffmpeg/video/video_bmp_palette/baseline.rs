// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges { include!("ranges.rs"); }
use ranges::{admitted, read, write};

#[no_mangle]
pub unsafe extern "C" fn rust_video_bmp_palette(
    source: *const u8, source_size: usize, target: *mut u8, target_size: usize,
    format: u64, big_endian: u64,
) -> bool {
    if !admitted([read(source, source_size), write(target, target_size)]) ||
        format != 10 || source_size < 1024 || target_size < 1078 { return false; }
    let input = std::slice::from_raw_parts(source, 1024);
    let output = std::slice::from_raw_parts_mut(target.add(54), 1024);
    for (src, dst) in input.chunks_exact(4).zip(output.chunks_exact_mut(4)) {
        let bytes = [src[0], src[1], src[2], src[3]];
        let color = if big_endian == 0 { u32::from_le_bytes(bytes) } else { u32::from_be_bytes(bytes) };
        dst.copy_from_slice(&(color & 0x00ff_ffff).to_le_bytes());
    }
    true
}
