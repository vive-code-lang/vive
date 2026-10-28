use std::collections::HashSet;
use std::hash::{BuildHasherDefault, DefaultHasher};

#[cfg(all(owned, not(slice_owner)))]
type Item = Box<[u64; 2]>;
#[cfg(all(owned, slice_owner))]
type Item = Box<[u64]>;
#[cfg(not(owned))]
type Item = u64;
type Set = HashSet<Item, BuildHasherDefault<DefaultHasher>>;

#[cfg(owned)]
fn make(i: u64) -> Item { Box::new([i, i ^ 90]) }
#[cfg(not(owned))]
fn make(i: u64) -> Item { i }
#[cfg(owned)]
fn tag(x: &Item) -> u64 { x[0] }
#[cfg(not(owned))]
fn tag(x: &Item) -> u64 { *x }

fn rejected(id: u64, mode: u64) -> bool { mode == 1 || (mode == 2 && id & 1 == 0) }

#[cfg_attr(markers, no_mangle)]
#[cfg_attr(markers, inline(never))]
#[cfg_attr(not(markers), inline(always))]
fn xatu_hash_filter_region(set: &mut Set, mode: u64, operation: u64) -> u64 {
    let mut removed = 0u64;
    if operation == 0 {
        set.retain(|item| {
            let id = tag(item);
            let reject = rejected(id, mode);
            if reject { removed = removed.wrapping_add(id + 1); }
            !reject
        });
    } else {
        for item in set.extract_if(|v| rejected(tag(v), mode)) {
            removed = removed.wrapping_add(tag(&item) + 1);
        }
    }
    removed
}

#[no_mangle]
#[inline(never)]
pub extern "C" fn rust_hash_filter_work(n: u64, reserve: u64, mode: u64, operation: u64, result: &mut u64) -> bool {
    let mut set = Set::with_capacity_and_hasher(reserve as usize, Default::default());
    for i in 0..n { set.insert(make(i)); }
    if operation == 2 {
        *result = set.capacity() as u64;
        return true;
    }
    let removed = xatu_hash_filter_region(&mut set, mode, operation);
    let remaining = set.into_iter().fold(0u64, |sum, item| sum.wrapping_add(tag(&item) + 1));
    *result = removed.wrapping_mul(33).wrapping_add(remaining);
    true
}
