// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod range { include!("ranges.rs"); }
use range::{admitted, write, result};
fn inverse(x: [i16; 4]) -> [i32; 4] {
    let [x0, x1, x2, x3] = x.map(i32::from);
    let (even, odd) = (x0 + x2, x0 - x2);
    let (a, b) = ((x1 >> 1) - x3, x1 + (x3 >> 1));
    [even + b, odd + a, odd - a, even - b]
}
unsafe fn idct<const DC: bool>(p: *mut u8, n: usize, c: *mut u8, m: usize, stride: u64, written: *mut u64) -> bool {
    if !admitted([write(p,n), write(c,m), result(written)]) { return false; }
    let pitch = (stride as i64).unsigned_abs() as usize;
    if m < 32 || n < 4 || pitch > (n - 4) / 3 { return false; }
    let block = std::slice::from_raw_parts_mut(c, 32);
    let row = |y| p.add((if stride as i64 >= 0 { y } else { 3 - y }) * pitch);
    if DC {
        let delta = (i32::from(i16::from_le_bytes([block[0], block[1]])) + 32) >> 6;
        for y in 0..4 {
            for pixel in std::slice::from_raw_parts_mut(row(y), 4) {
                *pixel = (i32::from(*pixel) + delta).clamp(0, 255) as u8;
            }
        }
        block[..2].fill(0);
    } else {
        let mut a: [i16; 16] = std::array::from_fn(|i| i16::from_le_bytes([block[i*2],block[i*2+1]]));
        a[0] = a[0].wrapping_add(32);
        for x in 0..4 {
            let output = inverse(std::array::from_fn(|y| a[4*y+x]));
            for y in 0..4 { a[4*y+x] = output[y] as i16; }
        }
        for x in 0..4 {
            let output = inverse(a[4*x..4*x+4].try_into().unwrap());
            for y in 0..4 {
                let pixel = &mut *row(y).add(x);
                *pixel = (i32::from(*pixel) + (output[y] >> 6)).clamp(0, 255) as u8;
            }
        }
        block.fill(0);
    }
    written.write(16); true
}
