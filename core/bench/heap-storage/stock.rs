use std::collections::BinaryHeap;
use std::io::{self, BufRead};

type Heap = BinaryHeap<Box<[u64]>>;

fn item(i: u64) -> Box<[u64]> { Box::from([i, i ^ 90]) }

fn observe(heap: &Heap, mut h: u64) -> u64 {
    let v = heap.as_slice();
    assert_eq!(v.len(), heap.len());
    assert!(heap.len() <= heap.capacity());
    for i in 1..v.len() { assert!(v[(i-1)/2] >= v[i]); }
    let sum = v.iter().map(|x| (x[0]+1)*(x[0]+1)).sum::<u64>();
    for value in [v.len() as u64, v.first().map_or(0, |x| x[0]+1), sum] {
        h = h.wrapping_mul(33).wrapping_add(value);
    }
    h
}

fn trace(n: u64, cap: u64, extra: u64, mode: u64) -> u64 {
    let mut heap = Heap::with_capacity(cap as usize);
    for i in 0..n { heap.push(item(i)); }
    let mut h = observe(&heap, 7);
    if mode >= 2 { heap.clear(); }
    let ok = if mode & 1 == 0 { heap.try_reserve(extra as usize) }
             else { heap.try_reserve_exact(extra as usize) }.is_ok();
    h = observe(&heap, h.wrapping_mul(33).wrapping_add(u64::from(ok)));
    heap.push(item(n));
    h = observe(&heap, h);
    while let Some(x) = heap.pop() { h = h.wrapping_mul(33).wrapping_add(x[0]); }
    h
}

fn main() {
    for line in io::stdin().lock().lines() {
        let args: Vec<u64> = line.unwrap().split_whitespace().map(|v| v.parse().unwrap()).collect();
        println!("{}", trace(args[0], args[1], args[2], args[3]));
    }
}
