use std::cmp::Ordering;
use std::collections::VecDeque;

#[cfg(owner)]
type Element = Box<[u64]>;
#[cfg(not(owner))]
type Element = u64;

#[cfg(owner)]
fn make(v: u64) -> Element { Box::from([v, v ^ 90]) }
#[cfg(not(owner))]
fn make(v: u64) -> Element { v }

pub struct Fixture(VecDeque<Element>);

#[no_mangle]
pub extern "C" fn state_make(n: u64, mode: u64) -> *mut Fixture {
    let front = if mode & 1 != 0 { n / 4 } else { 0 };
    let mut q = VecDeque::with_capacity(n as usize);
    for i in 0..n {
        let rank = if i < front { front - i - 1 } else { i };
        let item = make(rank.wrapping_mul(33).wrapping_add(7));
        if i < front { q.push_front(item); } else { q.push_back(item); }
    }
    Box::into_raw(Box::new(Fixture(q)))
}

fn digest(h: u64, v: &Element, pivot: &Element) -> u64 {
    let code = match v.cmp(pivot) {
        Ordering::Less => 0, Ordering::Equal => 1, Ordering::Greater => 2,
    };
    h.wrapping_mul(33).wrapping_add(code)
}

fn visit(q: &VecDeque<Element>, mode: u64) -> u64 {
    let n = q.len();
    let mut h = 7;
    if n == 0 { return h; }
    let pivot = &q[n / 2];
    let op = mode >> 1;
    if op == 0 { return digest(h, &q[n / 4], pivot); }
    let start = (n / 4).saturating_sub(4);
    let bounds = match op {
        1 => n / 4..n / 4,
        2 => n / 4..n / 4 + 1,
        3 => start..(start + 8).min(n),
        7 => 0..n,
        _ => n / 8..n - n / 8,
    };
    let mut iter = q.range(bounds);
    let mut back = op == 5;
    loop {
        let item = if back { iter.next_back() } else { iter.next() };
        let Some(value) = item else { return h };
        h = digest(h, value, pivot);
        back ^= op == 6;
    }
}

#[no_mangle]
pub extern "C" fn state_query(s: &Fixture, mode: u64, result: &mut u64) -> bool {
    *result = visit(&s.0, mode);
    true
}

#[no_mangle]
pub unsafe extern "C" fn state_drop(s: *mut Fixture) {
    drop(Box::from_raw(s));
}
