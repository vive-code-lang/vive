#![deny(unsafe_code)]
#[cfg(owned)]
type Item = Box<[u64]>;
#[cfg(not(owned))]
type Item = u64;

#[cfg(owned)]
fn make(i: u64) -> Item { Box::from([i, i ^ 90]) }
#[cfg(not(owned))]
fn make(i: u64) -> Item { i }
#[cfg(owned)]
fn tag(x: &Item) -> u64 { x[0] }
#[cfg(not(owned))]
fn tag(x: &Item) -> u64 { *x }
#[cfg(owned)]
fn change(x: &mut Item) -> u64 {
    x[0] ^= 256;
    x[1] = x[0] ^ 90;
    x[0]
}
#[cfg(not(owned))]
fn change(x: &mut Item) -> u64 { *x ^= 256; *x }
fn fold(h: u64, x: u64) -> u64 { h.wrapping_mul(33).wrapping_add(x) }

#[allow(unsafe_code)]
#[cfg_attr(markers, no_mangle)]
#[cfg_attr(markers, inline(never))]
#[cfg_attr(not(markers), inline(always))]
fn xatu_filter_region(vec: &mut Vec<Item>, first: usize, end: usize, action: u64) -> u64 {
    let mode = action & 3;
    let (mut calls, mut removed) = (0u64, 7u64);
    let mut choose = |x: &mut Item| {
        let v = change(x);
        calls += 1;
        match mode { 0 => false, 2 => v & 1 == 0, _ => true }
    };
    if action < 4 {
        let limit = if mode == 3 { 1 } else { usize::MAX };
        for x in vec.extract_if(first..end, &mut choose).take(limit) {
            removed = fold(removed, tag(&x));
        }
    } else {
        vec.retain_mut(|x| {
            if !choose(x) { return true; }
            removed = fold(removed, tag(x));
            false
        });
    }
    fold(removed, calls)
}

#[allow(unsafe_code)]
#[no_mangle]
#[inline(never)]
pub extern "C" fn rust_extract_work(n: u64, first: u64, end: u64, action: u64, result: &mut u64) -> bool {
    let mut vec = Vec::with_capacity(n as usize);
    for i in 0..n { vec.push(make(i)); }
    let mut h = xatu_filter_region(&mut vec, first as usize, end as usize, action);
    while let Some(x) = vec.pop() { h = fold(h, tag(&x)); }
    *result = h;
    true
}
