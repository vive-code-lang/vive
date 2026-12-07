// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod view;

const FORMATS: [(u8, u8); 16] = [
    (0,0), (1,1), (1,2), (1,4), (0,0), (2,2), (2,4), (2,8),
    (0,0), (3,3), (3,6), (3,12), (0,0), (4,4), (4,8), (4,16),
];

#[no_mangle]
pub unsafe extern "C" fn rust_pixel_format(tag: u64, channels: *mut u64, stride: *mut u64) -> bool {
    if !view::admitted(channels as usize, 8, stride) { return false }
    let i = if (0x80..0x90).contains(&tag) { tag - 0x80 } else { 0 };
    let (n, bytes) = FORMATS[i as usize];
    *channels = n as u64;
    *stride = bytes as u64;
    true
}
