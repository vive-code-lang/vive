// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges;
use ranges::{admitted, read, write};

#[inline]
fn sample(a: u8, b: u8, c: u8, d: u8, w: &[i32; 4]) -> u8 {
    let value = i32::from(a)*w[0] + i32::from(b)*w[1] + i32::from(c)*w[2] + i32::from(d)*w[3] + 64;
    (value >> 7).clamp(0, 255) as u8
}

fn filter(source: &[u8], dest: &mut [u8], scratch: &mut [u8], mut first: u64, mut output: u64,
          stride: u64, h: [i32; 4], v: [i32; 4]) -> bool {
    for y in 0..11 {
        let Some(row) = source.get(first as usize..).and_then(|s| s.get(..11)) else { return false };
        let Some(tmp) = scratch.get_mut(8*y..8*y+8) else { return false };
        for x in 0..8 { tmp[x] = sample(row[x], row[x+1], row[x+2], row[x+3], &h); }
        first = first.wrapping_add(stride);
    }
    for y in 0..8 {
        let Some(row) = dest.get_mut(output as usize..).and_then(|s| s.get_mut(..8)) else { return false };
        let tmp = &scratch[8*y..8*y+32];
        for x in 0..8 { row[x] = sample(tmp[x], tmp[x+8], tmp[x+16], tmp[x+24], &v); }
        output = output.wrapping_add(stride);
    }
    true
}

#[no_mangle]
pub unsafe extern "C" fn rust_video_vp6_diagonal(source: *const u8, source_size: usize,
        dest: *mut u8, dest_size: usize, scratch: *mut u8, scratch_size: usize,
        first: u64, output: u64, stride: u64, h0: u64, h1: u64, h2: u64, h3: u64,
        v0: u64, v1: u64, v2: u64, v3: u64) -> bool {
    if !admitted([read(source, source_size), write(dest, dest_size), write(scratch, scratch_size)]) {
        return false;
    }
    let source = if source_size == 0 { &[] } else { std::slice::from_raw_parts(source, source_size) };
    let dest = if dest_size == 0 { &mut [] } else { std::slice::from_raw_parts_mut(dest, dest_size) };
    let scratch = if scratch_size == 0 { &mut [] } else { std::slice::from_raw_parts_mut(scratch, scratch_size) };
    let h = [h0,h1,h2,h3].map(|x| i32::from(x as i16));
    let v = [v0,v1,v2,v3].map(|x| i32::from(x as i16));
    filter(source, dest, scratch, first, output, stride, h, v)
}
