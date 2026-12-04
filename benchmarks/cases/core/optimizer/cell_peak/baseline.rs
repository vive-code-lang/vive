// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod view;

#[no_mangle]
pub unsafe extern "C" fn rust_cell_peak(p: *const u8, n: usize, seed: u64,
                                       divisor: u64, out: *mut u64) -> bool {
    if !view::admitted(p as usize, n, out) || divisor == 0 { return false; }
    let mut peak = 0;
    for i in 0..n/4 {
        let x = p.add(4*i).cast::<u32>().read_unaligned();
        peak = peak.max(u32::from_le(x));
    }
    *out = (seed / divisor) ^ u64::from(peak);
    true
}
