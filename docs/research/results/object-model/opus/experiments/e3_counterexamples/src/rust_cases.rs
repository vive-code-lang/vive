// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// E3 Rust: identity, interior mutation and result-slot cases that exist in safe Rust.
use std::cell::Cell;
#[inline(never)] pub fn same(a: &u64, b: &u64) -> bool { std::ptr::eq(a, b) }
#[inline(never)] pub fn read_frozen(a: &u64) -> u64 { *a }
#[inline(never)] pub fn read_around(c: &Cell<u64>, f: &dyn Fn()) -> u64 { let before = c.get(); f(); before * 10 + c.get() }
#[derive(Clone, Copy)] pub struct Big { pub w: [u64; 8] }
#[inline(never)] pub fn rotate(a: &Big) -> Big { let mut r = Big { w: [0; 8] }; for i in 0..8 { r.w[i] = a.w[(i + 1) % 8]; } r }
fn main() {
    let x = 1u64; let y = 1u64;
    println!("R1 same(&x,&x)={} same(&x,&y)={} read_frozen={}", same(&x, &x), same(&x, &y), read_frozen(&x));
    let c = Cell::new(1u64);
    println!("R2 read_around={}", read_around(&c, &|| c.set(2)));
    let mut b = Big { w: [1, 2, 3, 4, 5, 6, 7, 8] };
    b = rotate(&b);
    println!("R3 b=rotate(&b)={:?}", b.w);
}
