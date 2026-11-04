// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// E1 dependency crate. Independently authored for the Vive object-model study.
use std::ops::Add;

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Big { pub w: [u64; 8] } // 64 bytes: larger than 2 pointers -> Rust ABI passes indirectly

impl Add for Big {
    type Output = Big;
    #[inline]
    fn add(self, o: Big) -> Big {
        let mut r = self;
        let mut i = 0;
        while i < 8 { r.w[i] = r.w[i].wrapping_add(o.w[i]); i += 1; }
        r
    }
}

/// Generic, by value: instantiated in the *downstream* crate.
pub fn add_generic<T: Add<Output = T>>(lhs: T, rhs: T) -> T { lhs + rhs }
/// Generic, borrowed.
pub fn add_generic_ref<T: Copy + Add<Output = T>>(lhs: &T, rhs: &T) -> T { *lhs + *rhs }

/// Non-generic small leaf without attribute: eligible for rustc's automatic
/// cross-crate inlining only when this crate is optimized and non-incremental.
pub fn add_u64(lhs: u64, rhs: u64) -> u64 { lhs.wrapping_add(rhs) }
#[inline] pub fn add_u64_hint(lhs: u64, rhs: u64) -> u64 { lhs.wrapping_add(rhs) }
#[inline(never)] pub fn add_u64_never(lhs: u64, rhs: u64) -> u64 { lhs.wrapping_add(rhs) }

#[inline(never)] fn mix(x: u64) -> u64 { x.rotate_left(7) ^ 0x9e37 }
/// Non-leaf (contains a call): not automatically cross-crate inlinable.
pub fn add_u64_nonleaf(lhs: u64, rhs: u64) -> u64 { mix(lhs).wrapping_add(rhs) }

/// Borrowed scalars: the Rust ABI keeps these as pointers.
#[inline(never)] pub fn add_u64_ref(lhs: &u64, rhs: &u64) -> u64 { lhs.wrapping_add(*rhs) }

/// Large by-value arguments and result (indirect + return area in Rust ABI).
#[inline(never)] pub fn add_big(lhs: Big, rhs: Big) -> Big { lhs + rhs }
#[inline(never)] pub fn add_big_ref(lhs: &Big, rhs: &Big) -> Big { *lhs + *rhs }
/// Large by-value argument that the callee does NOT mutate: deduced readonly.
#[inline(never)] pub fn sum_big(b: Big) -> u64 { let mut s = 0u64; for x in b.w { s = s.wrapping_add(x); } s }
/// Large by-value argument that the callee DOES mutate in place.
#[inline(never)] pub fn sum_big_mut(mut b: Big) -> u64 { b.w[0] = b.w[0].wrapping_mul(3); let mut s = 0u64; for x in b.w { s = s.wrapping_add(x); } s }

#[repr(C)] #[derive(Clone, Copy)] pub struct CBig { pub w: [u64; 8] }
/// Same shape through the stable C ABI.
#[no_mangle] #[inline(never)] pub extern "C" fn vlib_add_cbig(lhs: CBig, rhs: CBig) -> CBig {
    let mut r = lhs; let mut i = 0; while i < 8 { r.w[i] = r.w[i].wrapping_add(rhs.w[i]); i += 1; } r
}
