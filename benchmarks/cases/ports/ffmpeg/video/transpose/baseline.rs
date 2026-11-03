// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
include!("ranges.rs");

#[no_mangle]
pub unsafe extern "C" fn rust_transpose(src: *const u8, n: usize, dst: *mut u8, cap: usize) -> bool {
    if !admitted([read(src, n), write(dst, cap)]) || n == 0 || cap == 0 { return false; }
    const W: usize = 192;
    const H: usize = 128;
    const PITCH: usize = (W + 16) * 4;
    let source = std::slice::from_raw_parts(src, n.min((H - 1) * PITCH + 4 * W));
    let dest = std::slice::from_raw_parts_mut(dst, cap.min(W * H * 4));
    if source.len() == (H - 1) * PITCH + 4 * W && dest.len() == W * H * 4 {
        for x0 in (0..W).step_by(8) {
            for y0 in (0..H).step_by(8) {
                for x in x0..x0+8 {
                    for y in y0..y0+8 {
                        let to = 4 * (x * H + y);
                        let from = y * PITCH + 4 * x;
                        dest[to..to+4].copy_from_slice(&source[from..from+4]);
                    }
                }
            }
        }
    } else {
        for x in 0..W {
            for y in 0..H {
                let from = y * PITCH + 4 * x;
                let to = 4 * (x * H + y);
                let Some(pixel) = source.get(from..from+4) else { return false };
                let Some(output) = dest.get_mut(to..to+4) else { return false };
                output.copy_from_slice(pixel);
            }
        }
    }
    true
}
