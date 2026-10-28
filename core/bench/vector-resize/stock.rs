use std::cell::RefCell;
use std::io::{self, BufRead};
use std::panic::{catch_unwind, AssertUnwindSafe};

thread_local! { static DROPS: RefCell<Vec<u64>> = const { RefCell::new(Vec::new()) }; }
struct Item(Box<[u64; 2]>);
impl Item {
    fn new(i: u64) -> Self { Self(Box::new([i, i ^ 90])) }
}
impl Drop for Item {
    fn drop(&mut self) { DROPS.with_borrow_mut(|d| d.push(self.0[0])); }
}
fn fold(h: u64, x: u64) -> u64 { h.wrapping_mul(33).wrapping_add(x) }

fn run(n: usize, cap: usize, target: usize, stop: usize, extra: bool) -> u64 {
    let mut vec = Vec::with_capacity(cap);
    vec.extend((0..n as u64).map(Item::new));
    let before = vec.as_ptr();
    let pointers: Vec<_> = vec.iter().map(|v| std::ptr::from_ref(v.0.as_ref())).collect();
    let mut calls = 0;
    let filled = catch_unwind(AssertUnwindSafe(|| vec.resize_with(target, || {
        calls += 1;
        if calls == stop { panic!("producer stopped"); }
        Item::new((n + calls - 1) as u64)
    }))).is_ok();
    let phase = if filled { 1 } else if calls == 0 { 3 } else { 2 };
    if filled && extra { drop(Item::new(999)); }
    if target <= cap || phase == 3 { assert_eq!(vec.as_ptr(), before); }
    for (v, p) in vec.iter().zip(pointers) { assert_eq!(std::ptr::from_ref(v.0.as_ref()), p); }
    let mut h = [phase, calls as u64, vec.len() as u64, vec.capacity() as u64]
        .into_iter().fold(7, fold);
    while let Some(v) = vec.pop() { h = fold(h, v.0[0]); }
    h
}
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let fields: Vec<usize> = line.unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        let [n, cap, target, stop, extra] = fields[..] else { unreachable!() };
        print!("{}", run(n, cap, target, stop, extra != 0));
        DROPS.with_borrow_mut(|d| { for tag in d.drain(..) { print!(" {tag}"); } });
        println!();
    }
}
