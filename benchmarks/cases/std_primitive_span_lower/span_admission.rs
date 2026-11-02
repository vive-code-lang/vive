// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use crate::byte_abi::{valid,disjoint};
pub type Range = (*const u8,usize);
pub fn words(p: *const u64, n: usize) -> Option<Range> {
    if n != 0 && p as usize % std::mem::align_of::<u64>() != 0 { return None }
    Some((p.cast(),n.checked_mul(8)?))
}
pub fn admits<const R: usize, const W: usize>(readers: [Range;R], writers: [Range;W]) -> bool {
    readers.iter().all(|&(p,n)| valid(p,n)) && writers.iter().enumerate().all(|(i,&(p,n))| {
        valid(p,n) && readers.iter().chain(&writers[..i]).all(|&(q,m)| disjoint(p,n,q,m))
    })
}
