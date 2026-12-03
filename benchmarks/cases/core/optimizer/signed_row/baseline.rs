// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod view;

#[no_mangle]
pub unsafe extern "C" fn rust_signed_row(src: *const u8, n: usize, dst: *mut u8, m: usize, count: u64) -> bool {
    if !view::valid(src as usize,n) || !view::valid(dst as usize,m)
        || !view::disjoint(src as usize,n,dst as usize,m) { return false; }
    let cells = count.min((n.min(m)/4) as u64);
    for i in 0..cells as usize {
        let x = i32::from_le(src.add(4*i).cast::<i32>().read_unaligned());
        dst.add(4*i).cast::<u32>().write_unaligned((x as f32).to_bits().to_le());
    }
    cells == count
}
