use std::cell::RefCell;
use std::io::{self, BufRead};

thread_local! { static DROPS: RefCell<Vec<u64>> = const { RefCell::new(Vec::new()) }; }

struct Item(Box<[u64; 2]>);

impl Item {
    fn new(i: u64) -> Self { Self(Box::new([i, i ^ 90])) }
}

impl Drop for Item {
    fn drop(&mut self) { DROPS.with_borrow_mut(|log| log.push(self.0[0])); }
}

fn run(n: usize, boundary: usize, mode: u64) -> u64 {
    let mut vec = Vec::with_capacity(n + 3);
    vec.extend((0..n as u64).map(Item::new));
    let backing = vec.as_ptr();
    let capacity = vec.capacity();
    let payloads: Vec<_> = vec.iter().map(|v| std::ptr::from_ref(v.0.as_ref())).collect();
    match mode {
        1 => vec.clear(),
        2 => { vec.truncate(boundary); vec.clear(); }
        3 => { vec.truncate(boundary); vec.truncate(boundary); }
        _ => vec.truncate(boundary),
    }
    for (item, address) in vec.iter().zip(payloads) {
        assert_eq!(std::ptr::from_ref(item.0.as_ref()), address);
    }
    let mut h = (7 * 33 + vec.len() as u64) * 33 + vec.capacity() as u64;
    vec.extend((n as u64..n as u64 + 2).map(Item::new));
    assert_eq!((vec.capacity(), vec.as_ptr()), (capacity, backing));
    while let Some(x) = vec.pop() {
        h = h.wrapping_mul(33).wrapping_add(x.0[0]);
    }
    h
}

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let a: Vec<u64> = line.split_whitespace().map(|s| s.parse().unwrap()).collect();
        print!("{}", run(a[0] as usize, a[1] as usize, a[2]));
        DROPS.with_borrow_mut(|drops| { for i in drops.drain(..) { print!(" {i}"); } });
        println!();
    }
}
