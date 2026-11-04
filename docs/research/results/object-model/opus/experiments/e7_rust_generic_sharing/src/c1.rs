// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#[inline(never)] pub fn c1_hash(xs: &[u32]) -> u64 { vgen::work::<u32>(xs) }
#[inline(never)] pub fn c1_rec(xs: &[u32]) -> u64 { vgen::work_rec::<u32>(xs) }
