// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::slice;

#[repr(C)] pub struct ReadPlane { data: *const u8, len: usize }
#[repr(C)] pub struct WritePlane { data: *mut u8, len: usize }

fn peaks16(left: &[u8], right: &[u8], dst: &mut [u8]) {
    let signed = |s: &[u8]| i16::from_le_bytes([s[0], s[1]]).unsigned_abs() as u32;
    for ((a, b), out) in left.chunks_exact(2).zip(right.chunks_exact(2)).zip(dst) {
        *out = ((signed(a).max(signed(b)) >> 7).min(255)) as u8;
    }
}

fn peaks32(left: &[u8], right: &[u8], dst: &mut [u8]) {
    let signed = |s: &[u8]| i32::from_le_bytes([s[0], s[1], s[2], s[3]]).unsigned_abs();
    for ((a, b), out) in left.chunks_exact(4).zip(right.chunks_exact(4)).zip(dst) {
        *out = ((signed(a).max(signed(b)) >> 23).min(255)) as u8;
    }
}

unsafe fn meter(input: ReadPlane, output: WritePlane,
    left: u64, right: u64, width: u64, frames: u64) -> bool {
    if width != 2 && width != 4 { return false; }
    let n = (frames as usize).min(output.len)
        .min(input.len.saturating_sub(left as usize) / width as usize)
        .min(input.len.saturating_sub(right as usize) / width as usize);
    if n > 0 {
        let data = slice::from_raw_parts(input.data, input.len);
        let dst = slice::from_raw_parts_mut(output.data, n);
        let end = n * width as usize;
        let x = &data[left as usize..left as usize + end];
        let y = &data[right as usize..right as usize + end];
        if width == 2 { peaks16(x, y, dst); } else { peaks32(x, y, dst); }
    }
    n as u64 == frames
}

#[no_mangle]
pub unsafe extern "C" fn rust_stereo_peaks(input: *const u8, input_size: usize,
    output: *mut u8, output_size: usize, left: u64, right: u64, width: u64, frames: u64) -> bool {
    meter(ReadPlane { data: input, len: input_size },
          WritePlane { data: output, len: output_size }, left, right, width, frames)
}
