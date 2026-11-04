// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Round 2 R1 (Rust, intended rejection): mutate a non-interior field of a value that is shared-borrowed for the call.
struct Holder { count: u64 }
fn observe(h: &Holder, cb: &mut dyn FnMut()) -> (u64, u64) { let a = h.count; cb(); (a, h.count) }
fn main() {
    let mut h = Holder { count: 1 };
    let r = observe(&h, &mut || h.count += 1);
    println!("{:?}", r);
}
