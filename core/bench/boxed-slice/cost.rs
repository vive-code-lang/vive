#[cfg(owned_duty)]
type Item = Box<[u64; 2]>;
#[cfg(not(owned_duty))]
type Item = u64;

#[cfg(owned_duty)]
fn make_item(x: u64) -> Item { Box::new([x, x ^ 90]) }
#[cfg(not(owned_duty))]
fn make_item(x: u64) -> Item { x }

#[cfg(owned_duty)]
fn tag(x: Item) -> u64 { x[0] }
#[cfg(not(owned_duty))]
fn tag(x: Item) -> u64 { x }

#[cfg_attr(boxed_markers, no_mangle)]
#[cfg_attr(boxed_markers, inline(never))]
#[cfg_attr(not(boxed_markers), inline(always))]
fn xatu_into_box(v: Vec<Item>) -> Box<[Item]> { v.into_boxed_slice() }

#[cfg_attr(boxed_markers, no_mangle)]
#[cfg_attr(boxed_markers, inline(never))]
#[cfg_attr(not(boxed_markers), inline(always))]
fn xatu_into_vec(b: Box<[Item]>) -> Vec<Item> { b.into_vec() }

#[no_mangle]
#[inline(never)]
pub extern "C" fn rust_boxed_work(n: u64, spare: u64, base: u64, _unused: u64, out: &mut u64) -> bool {
    let mut v = Vec::with_capacity((n + spare) as usize);
    for i in 0..n { v.push(make_item(base.wrapping_add(i))); }
    let b = xatu_into_box(v);
    let mut v = xatu_into_vec(b);
    let mut h = 7u64;
    while let Some(x) = v.pop() { h = h.wrapping_mul(33).wrapping_add(tag(x)); }
    *out = h;
    true
}
