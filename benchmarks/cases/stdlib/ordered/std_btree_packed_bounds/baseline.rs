// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges;
use ranges::*;
use std::collections::BTreeMap;
use std::ops::Bound::{Excluded, Included, Unbounded};

fn sweep(mut rows: &[u8], queries: &[u8], passes: u64) -> Option<u64> {
    let mut tree = BTreeMap::new();
    while !rows.is_empty() {
        let (&[tag, nk, nv], tail) = rows.split_first_chunk::<3>()?;
        let (key, tail) = tail.split_at_checked(usize::from(nk))?;
        let (value, tail) = tail.split_at_checked(usize::from(nv))?;
        tree.insert((tag, key.to_vec()), value.to_vec());
        rows = tail;
    }
    let mut h = 7u64;
    for _ in 0..passes {
        let mut q = queries;
        while !q.is_empty() {
            let (&[tag, flags, len], tail) = q.split_first_chunk::<3>()?;
            let (bytes, tail) = tail.split_at_checked(usize::from(len))?;
            q = tail;
            let key = (tag, bytes.to_vec());
            let bound = if flags & 1 == 0 { Included(&key) } else { Excluded(&key) };
            let found = if flags >> 1 != 0 { tree.range((Unbounded, bound)).next_back() }
                        else { tree.range((bound, Unbounded)).next() };
            h = h.wrapping_mul(33);
            if let Some((_, value)) = found { h = h.wrapping_add(u64::from(u32::from_be_bytes(*value.first_chunk::<4>()?))); }
        }
    }
    Some(h)
}
#[no_mangle]
pub unsafe extern "C" fn rust_std_btree_packed_bounds(rows: *const u8, nr: usize, queries: *const u8, nq: usize, passes: u64, out: *mut u64) -> bool {
    if !admitted([read(rows, nr), read(queries, nq), result(out)]) { return false; }
    let rows = if nr == 0 { &[] } else { std::slice::from_raw_parts(rows, nr) };
    let queries = if nq == 0 { &[] } else { std::slice::from_raw_parts(queries, nq) };
    match sweep(rows, queries, passes) { Some(h) => { *out = h; true }, None => false }
}
