use std::{cell::RefCell, io::{self, BufRead}, panic::{catch_unwind, AssertUnwindSafe}};

thread_local! { static DROPS: RefCell<Vec<u64>> = const { RefCell::new(Vec::new()) }; }
struct Member { tag: u64, data: Box<[u64; 2]> }
impl Drop for Member {
    fn drop(&mut self) { DROPS.with(|d| d.borrow_mut().push(self.tag)); }
}
fn mix(h: &mut u64, x: u64) { *h = h.wrapping_mul(33).wrapping_add(x); }
fn scan(view: &[Member], h: &mut u64) {
    mix(h, view.len() as u64);
    let child = &view[..];
    for item in child { mix(h, item.data[0]); }
}
fn finish(mut v: Vec<Member>, h: &mut u64) {
    mix(h, v.len() as u64);
    while let Some(x) = v.pop() { mix(h, x.tag); }
}
fn run(name: &str, n: usize, a: usize, b: usize, c: usize) -> u64 {
    let mut v = Vec::with_capacity(if name == "raw_view" && n == 0 { 0 } else { n + 2 });
    for i in 0..n as u64 { v.push(Member { tag: i, data: Box::new([i, i ^ 90]) }); }
    let mut h = 7;
    match name {
        "drain_view" => {
            if catch_unwind(AssertUnwindSafe(|| {
                let mut d = v.drain(a..b);
                mix(&mut h, 1);
                for step in 0.. {
                    scan(d.as_slice(), &mut h);
                    let back = if c < 2 { c } else { (c ^ step) & 1 };
                    let item = if back == 0 { d.next() } else { d.next_back() };
                    if let Some(x) = item { mix(&mut h, x.tag); } else { break; }
                }
            })).is_err() { mix(&mut h, 0); }
        }
        "into_view" => {
            let mut it = v.into_iter();
            for _ in 0..a { if let Some(x) = it.next() { mix(&mut h,x.tag); } else { break; } }
            for _ in 0..b { if let Some(x) = it.next_back() { mix(&mut h,x.tag); } else { break; } }
            scan(it.as_slice(), &mut h);
            v = it.collect();
        }
        "raw_view" => {
            if a > n { mix(&mut h,0); } else {
                mix(&mut h,1);
                if a < v.len() {
                    let x = v.remove(a);
                    mix(&mut h, x.tag);
                    drop(x);
                    if a < v.len() { mix(&mut h, v.pop().unwrap().tag); }
                }
                let raw = &v[a..];
                if let Some(view) = b.checked_add(c).and_then(|end| raw.get(b..end)) {
                    mix(&mut h,1);
                    scan(view,&mut h);
                    scan(view,&mut h);
                } else { mix(&mut h,0); }
            }
        }
        _ => unreachable!(),
    }
    finish(v, &mut h);
    h
}
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let name = std::env::args().nth(1).unwrap();
    for line in io::stdin().lock().lines() {
        let x: Vec<usize> = line.unwrap().split_whitespace().map(|w| w.parse().unwrap()).collect();
        print!("{}", run(&name,x[0],x[1],x[2],x[3]));
        DROPS.with(|d| { for tag in d.borrow_mut().drain(..) { print!(" {tag}"); } });
        println!();
    }
}
