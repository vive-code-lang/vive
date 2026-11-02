#[cfg(owned)]
type Item = Box<[u64]>;
#[cfg(not(owned))]
type Item = u64;

#[cfg(owned)]
fn make(tag: u64) -> Item { Box::new([tag, tag ^ 90]) }
#[cfg(not(owned))]
fn make(tag: u64) -> Item { tag }

#[cfg(owned)]
fn tag(x: &Item) -> u64 { x[0] }
#[cfg(not(owned))]
fn tag(x: &Item) -> u64 { *x }

#[cfg(owned)]
fn project(item: &mut Item) -> u8 {
    item[0] += 256;
    item[1] = item[0] ^ 90;
    item[0] as u8
}
#[cfg(not(owned))]
fn project(item: &mut Item) -> u8 {
    *item += 256;
    *item as u8
}

#[cfg(owned)]
const _: () = assert!(std::mem::size_of::<Item>() == 16);
#[cfg(not(owned))]
const _: () = assert!(std::mem::size_of::<Item>() == 8);

#[cfg_attr(markers, inline(never))]
#[cfg_attr(markers, unsafe(no_mangle))]
pub fn xatu_dedup_region(vec: &mut Vec<Item>, method: u64) -> u64 {
    let mut calls = 0;
    if method == 2 {
        vec.dedup_by(|later, earlier| {
            calls += 2;
            let a = project(later);
            a == project(earlier)
        });
    } else {
        vec.dedup_by_key(|item| {
            calls += 1;
            project(item)
        });
    }
    calls
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn vive_dedup_work(n: u64, shape: u64, method: u64, spare: u64, out: &mut u64) -> bool {
    let mut vec = Vec::with_capacity((n + spare) as usize);
    for i in 0..n {
        let tag = match shape { 0 => i, 1 => 0, 2 => i / 4, _ => i & 1 };
        vec.push(make(tag));
    }
    let mut h = 231 + xatu_dedup_region(&mut vec, method);
    while let Some(x) = vec.pop() {
        h = h.wrapping_mul(33).wrapping_add(tag(&x));
    }
    *out = h;
    true
}
