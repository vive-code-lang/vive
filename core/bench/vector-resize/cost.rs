#[cfg(all(owned, not(slice_owner)))]
type Item = Box<[u64; 2]>;
#[cfg(all(owned, slice_owner))]
type Item = Box<[u64]>;
#[cfg(not(owned))]
type Item = u64;

#[cfg(owned)]
fn make(i: u64) -> Item { Box::new([i, i ^ 90]) }
#[cfg(not(owned))]
fn make(i: u64) -> Item { i }
#[cfg(owned)]
fn tag(v: &Item) -> u64 { v[0] }
#[cfg(not(owned))]
fn tag(v: &Item) -> u64 { *v }

#[cfg_attr(markers, no_mangle)]
#[cfg_attr(markers, inline(never))]
#[cfg_attr(not(markers), inline(always))]
fn xatu_resize_region(vec: &mut Vec<Item>, target: usize, seed: u64) -> u64 {
    let mut calls = 0;
    vec.resize_with(target, || {
        let item = make(seed.wrapping_add(calls));
        calls += 1;
        item
    });
    calls
}

#[no_mangle]
#[inline(never)]
pub extern "C" fn rust_resize_work(n: u64, cap: u64, target: u64, seed: u64, result: &mut u64) -> bool {
    let mut vec = Vec::with_capacity(cap as usize);
    for i in 0..n { vec.push(make(seed.wrapping_add(i))); }
    let calls = xatu_resize_region(&mut vec, target as usize, seed.wrapping_add(n));
    let mut h = 231 + calls;
    while let Some(v) = vec.pop() { h = h.wrapping_mul(33).wrapping_add(tag(&v)); }
    *result = h;
    true
}
