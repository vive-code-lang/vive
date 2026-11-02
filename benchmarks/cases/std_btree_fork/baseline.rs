// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#[allow(dead_code)]
mod stock {
    include!("stock.rs");

    pub fn forked_union(n: u64, mode: u64) -> u64 {
        let (right_base, operation, width) = if mode == 0 { (1, 0, 0) } else { (0, 4, 8) };
        clone_lifecycle([n, n, 0, right_base, 2, 2, operation, 1, width])
    }
}
#[no_mangle]
pub unsafe extern "C" fn rust_std_btree_fork(n: u64, mode: u64, out: *mut u64) -> bool {
    if mode > 1 { return false; }
    *out = stock::forked_union(n, mode);
    true
}
