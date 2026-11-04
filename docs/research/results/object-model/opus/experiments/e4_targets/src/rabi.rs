// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// E4 Rust: same shapes through the Rust ABI and the C ABI, compiled for several targets (no_std, emit only).
#![no_std]
#[derive(Clone, Copy)] pub struct R16 { pub a: u64, pub b: u64 }
#[derive(Clone, Copy)] pub struct R24 { pub a: u64, pub b: u64, pub c: u64 }
#[derive(Clone, Copy)] pub struct R64 { pub w: [u64; 8] }
#[repr(C)] #[derive(Clone, Copy)] pub struct C24 { pub a: u64, pub b: u64, pub c: u64 }
#[inline(never)] pub fn r_take16(s: R16) -> u64 { s.a.wrapping_add(s.b) }
#[inline(never)] pub fn r_take24(s: R24) -> u64 { s.a.wrapping_add(s.c) }
#[inline(never)] pub fn r_take64(s: R64) -> u64 { s.w[0].wrapping_add(s.w[7]) }
#[inline(never)] pub fn r_make24(x: u64) -> R24 { R24 { a: x, b: x + 1, c: x + 2 } }
#[inline(never)] pub fn r_ref(a: &u64, b: &u64) -> u64 { a.wrapping_add(*b) }
#[no_mangle] pub extern "C" fn c_take24(s: C24) -> u64 { s.a.wrapping_add(s.c) }
#[no_mangle] pub extern "C" fn c_make24(x: u64) -> C24 { C24 { a: x, b: x + 1, c: x + 2 } }
