use std::{cell::RefCell, io::{self, BufRead}, panic::{catch_unwind, AssertUnwindSafe}};

thread_local! { static EVENTS: RefCell<Vec<u64>> = const { RefCell::new(Vec::new()) }; }
struct Payload(Box<[u64; 2]>);
impl Payload {
    fn new(i: u64) -> Self { Self(Box::new([i, i ^ 90])) }
}
impl Drop for Payload {
    fn drop(&mut self) { EVENTS.with(|v| v.borrow_mut().push(self.0[0])); }
}
fn mix(h: &mut u64, x: u64) { *h = h.wrapping_mul(33).wrapping_add(x); }
fn consume(mut v: Vec<Payload>, h: &mut u64, length: bool) {
    if length { mix(h, v.len() as u64); }
    while let Some(x) = v.pop() { mix(h, x.0[0]); }
}

fn run(n: usize, m: usize, mode: u64, arg: usize) -> (bool, u64) {
    let mut v = Vec::with_capacity(if mode == 0 { n + arg } else { n });
    v.extend((0..n as u64).map(Payload::new));
    let mut donor = Vec::with_capacity(m);
    donor.extend((100..100 + m as u64).map(Payload::new));
    let mut h = 7;
    let needed = match mode { 0 => n + m, 1 => n, _ => n.wrapping_add(arg) };
    match mode {
        0 => { v.append(&mut donor); mix(&mut h, 1); }
        1 => match catch_unwind(AssertUnwindSafe(|| v.split_off(arg))) {
            Ok(suffix) => { mix(&mut h, 1); consume(suffix, &mut h, true); }
            Err(_) => mix(&mut h, 0),
        },
        2 => mix(&mut h, v.try_reserve(arg).is_ok() as u64),
        _ => mix(&mut h, v.try_reserve_exact(arg).is_ok() as u64),
    }
    mix(&mut h, (v.capacity() >= needed) as u64);
    consume(donor, &mut h, true);
    consume(v, &mut h, true);
    (true, h)
}

fn held(first: u64, second: u64, at: usize) -> (bool, u64) {
    let mut v = Vec::with_capacity(2);
    let mut donor = Vec::with_capacity(1);
    v.push(Payload::new(first));
    donor.push(Payload::new(second));
    v.append(&mut donor);
    let mut h = 7;
    if let Ok(suffix) = catch_unwind(AssertUnwindSafe(|| v.split_off(at))) {
        consume(suffix, &mut h, false);
        consume(v, &mut h, false);
        consume(donor, &mut h, false);
        (true, h)
    } else {
        consume(v, &mut h, false);
        (false, 0)
    }
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let duty = std::env::args().nth(1).as_deref() == Some("held");
    for line in io::stdin().lock().lines() {
        let x: Vec<u64> = line.unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        let (ok, h) = if duty { held(x[0],x[1],x[2] as usize) }
                    else { run(x[0] as usize,x[1] as usize,x[2],x[3] as usize) };
        print!("{} {h}", u8::from(ok));
        EVENTS.with(|v| { for i in v.borrow_mut().drain(..) { print!(" {i}"); } });
        println!();
    }
}
