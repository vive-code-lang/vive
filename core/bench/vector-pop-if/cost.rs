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

#[allow(unsafe_code)]
#[cfg_attr(markers, no_mangle)]
#[cfg_attr(markers, inline(never))]
#[cfg_attr(not(markers), inline(always))]
fn xatu_pop_region(vec: &mut Vec<Item>, mode: u64) -> Option<Item> {
    vec.pop_if(|x| {
        let value = change(x);
        match mode { 0 => false, 1 => true, _ => value & 1 == 0 }
    })
}

#[allow(unsafe_code)]
#[no_mangle]
#[inline(never)]
pub extern "C" fn rust_pop_work(n: u64, mode: u64, seed: u64, spare: u64, result: &mut u64) -> bool {
    let mut vec = Vec::with_capacity((n+spare) as usize);
    for i in 0..n { vec.push(make(i.wrapping_add(seed))); }
    let mut h = 7u64;
    if let Some(item) = xatu_pop_region(&mut vec,mode) {
        h += 1;
        h = h.wrapping_mul(33).wrapping_add(tag(&item));
    }
    while let Some(item) = vec.pop() {
        h = h.wrapping_mul(33).wrapping_add(tag(&item));
    }
    *result = h;
    true
}
