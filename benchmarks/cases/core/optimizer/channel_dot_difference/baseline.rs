// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod view;

#[no_mangle]
pub unsafe extern "C" fn rust_channel_dot_difference(
    src: *const u8, ns: usize, dst: *mut u8, nd: usize, n: u64,
) -> bool {
    if !view::valid(src as usize,ns) || !view::valid(dst as usize,nd)
        || !view::disjoint(src as usize,ns,dst as usize,nd) { return false; }
    let count = n.min((ns/64).min(nd/8) as u64);
    for i in 0..count as usize {
        let x = |field: usize| {
            let bits = src.add(64*i+8*field).cast::<u64>().read_unaligned();
            f64::from_bits(u64::from_le(bits))
        };
        let y = (x(0)*x(1) + x(2)*x(3)) - (x(4)*x(5) + x(6)*x(7));
        dst.add(8*i).cast::<u64>().write_unaligned(y.to_bits().to_le());
    }
    count == n
}
