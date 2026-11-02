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
    for index in 0..256 {
        let raw = source.cast::<u32>().add(index).read_unaligned();
        let color = if big_endian == 0 { u32::from_le(raw) } else { u32::from_be(raw) };
        target.add(54).cast::<u32>().add(index).write_unaligned((color & 0x00ff_ffff).to_le());
    }
    true
}
