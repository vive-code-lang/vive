#![forbid(unsafe_code)]
use std::cell::RefCell;
use std::io::{self, BufRead};
use std::panic::{catch_unwind, AssertUnwindSafe};

thread_local! { static DROPS: RefCell<Vec<(usize, u64)>> = const { RefCell::new(Vec::new()) }; }
struct Item { origin: usize, payload: Box<[u64; 2]> }
impl Drop for Item {
    fn drop(&mut self) { DROPS.with_borrow_mut(|d| d.push((self.origin, self.payload[0]))); }
}
fn fold(h: u64, x: u64) -> u64 { h.wrapping_mul(33).wrapping_add(x) }

fn run(n: usize, first: usize, end: usize, limit: usize, mode: usize, stop: usize, shape: usize, retain: bool) -> u64 {
    let mut v = Vec::with_capacity(n + 3);
    for i in 0..n {
        let tag = if shape == 0 { i as u64 } else { i as u64 & 3 };
        v.push(Item { origin: i, payload: Box::new([tag, tag ^ 90]) });
    }
    let backing = v.as_ptr();
    let pointers: Vec<_> = v.iter().map(|x| std::ptr::from_ref(x.payload.as_ref())).collect();
    let (mut calls, mut yielded, mut removed) = (0usize, 0usize, 7u64);
    let complete = catch_unwind(AssertUnwindSafe(|| {
        let mut choose = |item: &mut Item| {
            assert_eq!(std::ptr::from_ref(item.payload.as_ref()), pointers[item.origin]);
            let step = calls;
            calls += 1;
            item.payload[0] ^= 256;
            item.payload[1] = item.payload[0] ^ 90;
            if calls == stop { panic!("predicate stopped"); }
            match mode {
                0 => false, 1 => true, 2 => item.payload[0] & 1 == 0,
                _ => (item.payload[0] + step as u64) & 3 == 1,
            }
        };
        if retain {
            assert_eq!((first, end), (0, n));
            assert!(limit > n);
            v.retain_mut(|item| {
                if !choose(item) { return true; }
                removed = fold(removed, item.payload[0]);
                yielded += 1;
                false
            });
        } else {
            for item in v.extract_if(first..end, &mut choose).take(limit) {
                assert_eq!(std::ptr::from_ref(item.payload.as_ref()), pointers[item.origin]);
                removed = fold(removed, item.payload[0]);
                yielded += 1;
            }
        }
    })).is_ok();
    let phase = if complete { 1 } else if first > end || end > n { 3 } else { 2 };
    assert_eq!((v.capacity(), v.as_ptr()), (n + 3, backing));
    let mut h = [phase, calls as u64, yielded as u64, removed, v.len() as u64, v.capacity() as u64]
        .into_iter().fold(7, fold);
    while let Some(item) = v.pop() {
        assert_eq!(std::ptr::from_ref(item.payload.as_ref()), pointers[item.origin]);
        h = fold(h, item.payload[0]);
    }
    h
}
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let a: Vec<usize> = line.unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        let [n, f, e, l, m, s, shape, retain] = a[..] else { unreachable!() };
        print!("{}", run(n, f, e, l, m, s, shape, retain == 1));
        DROPS.with_borrow_mut(|d| { for (i, tag) in d.drain(..) { print!(" {i},{tag}"); } });
        println!();
    }
}
