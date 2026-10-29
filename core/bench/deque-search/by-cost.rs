use std::collections::VecDeque;

#[cfg(not(owned))]
type Item = u64;
#[cfg(owned)]
type Item = Box<[u64]>;
trait Payload { fn make(key: u64) -> Self; fn key(&self) -> u64; }
impl Payload for u64 {
    fn make(key: u64) -> Self { key }
    fn key(&self) -> u64 { *self }
}
impl Payload for Box<[u64]> {
    fn make(key: u64) -> Self { vec![key, key^90].into_boxed_slice() }
    fn key(&self) -> u64 { self[0] }
}

#[no_mangle]
#[inline(never)]
pub fn deque_queries(ring: &VecDeque<Item>, n: u64, rounds: u64, mode: u64) -> u64 {
    let mask = n.wrapping_mul(2).wrapping_sub(1);
    let mut total = 0u64;
    for i in 0..rounds {
        let needle = i.wrapping_mul(2654435761).wrapping_add(17) & mask;
        let result = match mode {
            0 => ring.binary_search_by(|v| v.key().cmp(&needle)),
            1 => ring.binary_search_by_key(&needle, |v| (v.key() >> 1)*3),
            _ => Err(ring.partition_point(|v| v.key() < needle)),
        };
        let value = match result { Ok(p) => 2*p+1, Err(p) => 2*p };
        total = total.wrapping_mul(257).wrapping_add(value as u64);
    }
    total
}

#[no_mangle]
pub unsafe extern "C" fn vive_searching(n: u64, pivot: u64, rounds: u64, mode: u64, result: *mut u64) -> bool {
    let mut ring = VecDeque::with_capacity(n as usize);
    for id in (0..pivot).rev() { ring.push_front(Item::make(2*id)); }
    for id in pivot..n { ring.push_back(Item::make(2*id)); }
    result.write(deque_queries(&ring, n, rounds, mode));
    true
}
