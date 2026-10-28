use std::cell::RefCell;
use std::collections::VecDeque;
use std::io::{self, BufRead};

thread_local! { static DROPS: RefCell<Vec<u64>> = const { RefCell::new(Vec::new()) }; }
struct Item(Box<[u64; 2]>);

impl Item {
    fn new(id: usize) -> Self { Self(Box::new([id as u64, (id ^ 90) as u64])) }
}
impl Drop for Item {
    fn drop(&mut self) { DROPS.with_borrow_mut(|log| log.push(self.0[0])); }
}

fn run(n: usize, pivot: usize, limit: usize, mode: usize) -> u64 {
    let mut q = VecDeque::with_capacity((n + 2).next_power_of_two());
    let capacity = q.capacity();
    for id in (0..pivot).rev() { q.push_front(Item::new(id)); }
    for id in pivot..n { q.push_back(Item::new(id)); }
    let original: Vec<_> = q.iter().map(|x| (std::ptr::from_ref(x), std::ptr::from_ref(&*x.0))).collect();
    match mode {
        1 => q.clear(),
        2 => { q.truncate(limit); q.clear(); }
        3 => { q.truncate(limit); q.truncate(limit); }
        _ => q.truncate(limit),
    }
    for (x, pair) in q.iter().zip(original) {
        assert_eq!((std::ptr::from_ref(x), std::ptr::from_ref(&*x.0)), pair);
    }
    let mut h = 7 * 33 + q.len() as u64;
    q.push_back(Item::new(n));
    q.push_front(Item::new(n + 1));
    assert_eq!(q.capacity(), capacity);
    while let Some(item) = q.pop_back() {
        for word in item.0.iter() { h = h.wrapping_mul(33).wrapping_add(*word); }
    }
    h
}

fn main() {
    for line in io::stdin().lock().lines() {
        let args: Vec<usize> = line.unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        let [n,pivot,limit,mode]: [usize; 4] = args.try_into().unwrap();
        print!("{}", run(n,pivot,limit,mode));
        DROPS.with_borrow_mut(|log| { for id in log.drain(..) { print!(" {id}"); } });
        println!();
    }
}
