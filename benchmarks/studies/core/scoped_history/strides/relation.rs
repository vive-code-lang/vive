// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod generated;

#[no_mangle]
pub extern "C" fn relation(a: u64, w: u64, n: u64, p: u64,
                           b: u64, z: u64, m: u64, q: u64) -> u64 {
    generated::evaluate(a, w, n, p, b, z, m, q).expect("relation returns a classification")
}
