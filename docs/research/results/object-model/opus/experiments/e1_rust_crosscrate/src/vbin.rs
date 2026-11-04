// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// E1 downstream crate. Each probe is a named non-inlined wrapper so its body can be disassembled.
use std::hint::black_box;
use vlib::{Big, CBig};

#[no_mangle] #[inline(never)] pub fn probe_generic_u64(a: u64, b: u64) -> u64 { vlib::add_generic(a, b) }
#[no_mangle] #[inline(never)] pub fn probe_generic_ref_u64(a: u64, b: u64) -> u64 { vlib::add_generic_ref(&a, &b) }
#[no_mangle] #[inline(never)] pub fn probe_plain(a: u64, b: u64) -> u64 { vlib::add_u64(a, b) }
#[no_mangle] #[inline(never)] pub fn probe_hint(a: u64, b: u64) -> u64 { vlib::add_u64_hint(a, b) }
#[no_mangle] #[inline(never)] pub fn probe_never(a: u64, b: u64) -> u64 { vlib::add_u64_never(a, b) }
#[no_mangle] #[inline(never)] pub fn probe_nonleaf(a: u64, b: u64) -> u64 { vlib::add_u64_nonleaf(a, b) }
#[no_mangle] #[inline(never)] pub fn probe_ref(a: u64, b: u64) -> u64 { vlib::add_u64_ref(&a, &b) }
#[no_mangle] #[inline(never)] pub fn probe_big(a: &Big, b: &Big) -> Big { vlib::add_big(*a, *b) }
#[no_mangle] #[inline(never)] pub fn probe_big_ref(a: &Big, b: &Big) -> Big { vlib::add_big_ref(a, b) }
/// Pass the same local twice by value to a non-mutating callee: must the caller copy?
#[no_mangle] #[inline(never)] pub fn probe_sum_twice(seed: u64) -> u64 {
    let b = Big { w: [seed, seed + 1, seed + 2, seed + 3, seed + 4, seed + 5, seed + 6, seed + 7] };
    let b = black_box(b);
    vlib::sum_big(b).wrapping_add(vlib::sum_big(b))
}
#[no_mangle] #[inline(never)] pub fn probe_sum_mut_twice(seed: u64) -> u64 {
    let b = Big { w: [seed, seed + 1, seed + 2, seed + 3, seed + 4, seed + 5, seed + 6, seed + 7] };
    let b = black_box(b);
    vlib::sum_big_mut(b).wrapping_add(vlib::sum_big_mut(b))
}
#[no_mangle] #[inline(never)] pub fn probe_cbig(a: &CBig, b: &CBig) -> CBig { vlib::vlib_add_cbig(*a, *b) }

/// Same-crate private function with borrowed scalars: can O3 argument promotion
/// turn it into a by-value signature when the crate is one codegen unit?
#[inline(never)] fn local_ref(lhs: &u64, rhs: &u64) -> u64 { lhs.wrapping_add(*rhs) }
#[no_mangle] #[inline(never)] pub fn probe_local_ref(a: u64, b: u64) -> u64 { local_ref(&a, &b) }

fn main() {
    let a = black_box(40u64); let b = black_box(2u64);
    let big1 = black_box(Big { w: [1, 2, 3, 4, 5, 6, 7, 8] });
    let big2 = black_box(Big { w: [10, 20, 30, 40, 50, 60, 70, 80] });
    let c1 = CBig { w: big1.w }; let c2 = CBig { w: big2.w };
    let s = |x: Big| x.w.iter().fold(0u64, |acc, v| acc.wrapping_add(*v));
    println!("generic={} generic_ref={} plain={} hint={} never={} nonleaf={} ref={} local_ref={}",
        probe_generic_u64(a, b), probe_generic_ref_u64(a, b), probe_plain(a, b), probe_hint(a, b),
        probe_never(a, b), probe_nonleaf(a, b), probe_ref(a, b), probe_local_ref(a, b));
    println!("big_sum={} big_ref_sum={} cbig_sum={} sum_twice={} sum_mut_twice={}",
        s(probe_big(&big1, &big2)), s(probe_big_ref(&big1, &big2)),
        probe_cbig(&c1, &c2).w.iter().fold(0u64, |acc, v| acc.wrapping_add(*v)),
        probe_sum_twice(black_box(1)), probe_sum_mut_twice(black_box(1)));
}
