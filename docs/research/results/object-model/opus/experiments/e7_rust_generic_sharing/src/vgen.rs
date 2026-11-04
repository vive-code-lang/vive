// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#[inline(never)]
pub fn work<T: Copy + Into<u64>>(xs: &[T]) -> u64 {
    let mut h = 0xcbf29ce484222325u64;
    for &x in xs { h ^= x.into(); h = h.wrapping_mul(0x100000001b3); }
    h
}
/// Control added after the first run: no `#[inline(never)]`. Recursion keeps an out-of-line instance.
pub fn work_rec<T: Copy + Into<u64>>(xs: &[T]) -> u64 {
    match xs.split_first() {
        None => 0xcbf29ce484222325u64,
        Some((&x, rest)) => (work_rec(rest) ^ x.into()).wrapping_mul(0x100000001b3),
    }
}
