use std::collections::BTreeMap;
use std::ops::Bound::{Included, Unbounded};

fn fold(h: u64, x: u64) -> u64 { h.wrapping_mul(33).wrapping_add(x) }
fn fold_key(mut h: u64, key: &[u8]) -> u64 {
    h = fold(h, key.len() as u64);
    for &b in key { h = fold(h, b as u64); }
    h
}

#[no_mangle]
pub unsafe extern "C" fn vive_packed_pair(
    src: *const u8, len: usize, a: usize, an: usize, b: usize, bn: usize, out: &mut u64,
) -> bool {
    let bytes = std::slice::from_raw_parts(src, len);
    let copy = |at: usize, n: usize| bytes.get(at..)?.get(..n).map(Box::<[u8]>::from);
    let (Some(x), Some(y)) = (copy(a, an), copy(b, bn)) else { return false; };
    let order = match x.cmp(&y) {
        std::cmp::Ordering::Less => 0, std::cmp::Ordering::Equal => 1, std::cmp::Ordering::Greater => 2,
    };
    let h = fold(fold(order, x.starts_with(&y) as u64), y.starts_with(&x) as u64);
    *out = fold_key(fold_key(h, &x), &y);
    true
}

#[no_mangle]
pub unsafe extern "C" fn vive_packed_index(
    src: *const u8, len: usize, prefix: *const u8, plen: usize, limit: u64, out: &mut u64,
) -> bool {
    let mut bytes = std::slice::from_raw_parts(src, len);
    let mut tree = BTreeMap::<Box<[u8]>,u64>::new();
    let mut id = 0;
    while let Some((&n, tail)) = bytes.split_first() {
        let Some(key) = tail.get(..n as usize) else { return false; };
        tree.entry(key.into()).or_insert(id);
        bytes = &tail[n as usize..];
        id += 1;
    }
    let query = Box::<[u8]>::from(std::slice::from_raw_parts(prefix, plen));
    let mut h = 1;
    let mut count = 0;
    for (key, &val) in tree.range::<[u8], _>((Included(query.as_ref()), Unbounded)).take(limit as usize) {
        if !key.starts_with(&query) { break; }
        h = fold(fold_key(h, key), val);
        count += 1;
    }
    *out = fold(h, count);
    true
}
