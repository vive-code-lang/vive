use std::collections::VecDeque;
include!("region.rs");

#[cfg(owned)] type Item = Box<[u64]>;
#[cfg(not(owned))] type Item = u64;
#[cfg(owned)] fn make(id: u64) -> Item { Box::from([id, id ^ 90]) }
#[cfg(not(owned))] fn make(id: u64) -> Item { id }
#[cfg(owned)] fn tag(item: Item) -> u64 { item[0] }
#[cfg(not(owned))] fn tag(item: Item) -> u64 { item }

#[no_mangle]
pub extern "C" fn run_resident_swap(n: usize, front: usize, shape: u64, spare: usize, out: &mut u64) -> bool {
    let mut q = VecDeque::with_capacity(n + spare);
    for i in 0..n {
        if i < front { q.push_front(make(i as u64)); } else { q.push_back(make(i as u64)); }
    }
    let (a, b) = match shape {
        1 => (n / 2, n / 2), 2 => (n / 2 - 1, n / 2), 3 => (n, n - 1), _ => (0, n - 1),
    };
    unsafe { queue_mark(1); }
    let ok = a < q.len() && b < q.len();
    if ok { q.swap(a, b); }
    unsafe { queue_mark(0); }
    let h: u64 = if ok { 11 } else { 13 };
    *out = q.into_iter().fold(h, |h, item| h.wrapping_mul(33).wrapping_add(tag(item)));
    true
}
