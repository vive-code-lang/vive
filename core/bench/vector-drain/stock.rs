use std::cell::RefCell;
use std::io::{self, BufRead};
use std::panic::{catch_unwind, AssertUnwindSafe};

thread_local! { static DROPS: RefCell<Vec<u64>> = const { RefCell::new(Vec::new()) }; }
struct Item(Box<[u64; 2]>);
impl Item {
    fn new(i: u64) -> Self { Self(Box::new([i, i ^ 90])) }
    fn tag(&self) -> u64 { self.0[0] }
    fn address(&self) -> *const [u64; 2] { std::ptr::from_ref(self.0.as_ref()) }
}
impl Drop for Item {
    fn drop(&mut self) { DROPS.with_borrow_mut(|drops| drops.push(self.tag())); }
}
fn mix(h: &mut u64, x: u64) { *h = h.wrapping_mul(33).wrapping_add(x); }

fn range(n: usize, first: usize, end: usize, mode: u64) -> u64 {
    let mut v = Vec::with_capacity(n + 2);
    v.extend((0..n as u64).map(Item::new));
    let backing = v.as_ptr();
    let addresses: Vec<_> = v.iter().map(Item::address).collect();
    let mut h = 7;
    if first > end || end > n {
        assert!(catch_unwind(AssertUnwindSafe(|| drop(v.drain(first..end)))).is_err());
        mix(&mut h, 2);
    } else {
        mix(&mut h, 1);
        let mut d = v.drain(first..end);
        for pos in 0.. {
            mix(&mut h, d.len() as u64);
            if d.len() == 0 {
                assert!(d.next().is_none() && d.next_back().is_none());
                break;
            }
            if mode == 4 || (mode == 5 && pos == 1) { break; }
            let back = if mode == 5 { true } else if mode < 2 { mode == 1 }
                       else { (mode ^ pos) & 1 == 1 };
            let item = if back { d.next_back() } else { d.next() }.unwrap();
            assert_eq!(addresses[item.tag() as usize], item.address());
            mix(&mut h, item.tag());
        }
    }
    assert_eq!(backing, v.as_ptr());
    for item in &v { assert_eq!(addresses[item.tag() as usize], item.address()); }
    mix(&mut h, v.len() as u64);
    mix(&mut h, v.capacity() as u64);
    v.push(Item::new(n as u64));
    assert_eq!(backing, v.as_ptr());
    while let Some(item) = v.pop() { mix(&mut h, item.tag()); }
    h
}

fn held(a: u64, b: u64, return_item: bool) -> u64 {
    let mut v = Vec::with_capacity(2);
    v.push(Item::new(a));
    let original = v[0].address();
    let mut d = v.drain(0..1);
    let first = d.next().unwrap();
    drop(d);
    v.push(Item::new(b));
    let mut h = 7;
    let second = v.pop().unwrap();
    mix(&mut h, second.tag());
    drop(second);
    assert_eq!(first.address(), original);
    if return_item {
        v.push(first);
        let item = v.pop().unwrap();
        mix(&mut h, item.tag());
    } else { mix(&mut h, first.tag()); }
    h
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let pending = std::env::args().nth(1).as_deref() == Some("held");
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let a: Vec<u64> = line.split_whitespace().map(|s| s.parse().unwrap()).collect();
        let h = if pending { held(a[0], a[1], a[2] != 0) }
                else { range(a[0] as usize, a[1] as usize, a[2] as usize, a[3]) };
        print!("{h}");
        DROPS.with_borrow_mut(|v| { for id in v.drain(..) { print!(" {id}"); } });
        println!();
    }
}
