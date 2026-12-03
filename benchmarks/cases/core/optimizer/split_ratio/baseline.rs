// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod view;

#[no_mangle]
pub unsafe extern "C" fn rust_split_ratio(a: *const u8, na: usize, b: *const u8, nb: usize,
                                           dst: *mut u8, n: usize, count: u64, base: u64) -> bool {
    if !view::valid(dst as usize,n) || !view::valid(a as usize,na) || !view::valid(b as usize,nb)
        || !view::disjoint(a as usize,na,dst as usize,n)
        || !view::disjoint(b as usize,nb,dst as usize,n) { return false; }
    let divide = |i: usize| {
        let x = u64::from_le(a.add(8*i).cast::<u64>().read_unaligned());
        let y = u64::from_le(b.add(8*i).cast::<u64>().read_unaligned());
        let q = f64::from_bits(x) / f64::from_bits(y);
        dst.add(8*i).cast::<u64>().write_unaligned(q.to_bits().to_le());
        (x >> 32) as u32
    };
    let rows = count.min((na.min(nb).min(n)/8) as u64);
    let both = rows.min((n as u64).saturating_sub(base)/4);
    for i in 0..both as usize {
        let high = divide(i);
        dst.add(base as usize+4*i).cast::<u32>().write_unaligned(high.to_be());
    }
    if both < rows { divide(both as usize); }
    both == count
}
