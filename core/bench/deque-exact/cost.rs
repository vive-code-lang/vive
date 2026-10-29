use std::collections::VecDeque;

#[cfg(owned)]
type Item = Box<[u64]>;
#[cfg(not(owned))]
type Item = u64;
#[cfg(clock)]
extern "C" { fn ring_start(); fn ring_stop(); }

trait Payload {
    fn make(i:u64) -> Self;
    fn tag(&self) -> u64;
}
impl Payload for u64 {
    fn make(i:u64) -> Self { i }
    fn tag(&self) -> u64 { *self }
}
impl Payload for Box<[u64]> {
    fn make(i:u64) -> Self { vec![i,i^90].into_boxed_slice() }
    fn tag(&self) -> u64 { assert_eq!(self[1],self[0]^90); self[0] }
}

#[no_mangle]
#[inline(never)]
fn ring_work(q:&mut VecDeque<Item>, extra:usize, turns:usize) -> bool {
    if turns==0 { return q.try_reserve_exact(extra).is_ok(); }
    for _ in 0..turns {
        let item=q.pop_front().unwrap();
        q.push_back(item);
    }
    true
}

#[no_mangle]
pub unsafe extern "C" fn vive_reserve(out:*mut u64, bytes:usize, n:usize, cap:usize,
                                      pivot:usize, extra:usize, turns:usize, result:*mut u64) -> bool {
    let mut q=VecDeque::with_capacity(cap);
    for i in (0..pivot).rev() { q.push_front(Item::make(i as u64)); }
    for i in pivot..n { q.push_back(Item::make(i as u64)); }
    #[cfg(clock)]
    ring_start();
    let ok=ring_work(&mut q,extra,turns);
    #[cfg(clock)]
    ring_stop();
    if !ok { return false; }
    let dest=std::slice::from_raw_parts_mut(out,bytes/8);
    for i in (0..n).rev() { dest[i]=q.pop_back().unwrap().tag(); }
    result.write(q.capacity() as u64);
    true
}
