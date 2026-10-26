use std::collections::{HashMap, VecDeque};
use std::hash::{BuildHasherDefault, Hasher};

fn next(x: u64) -> u64 {
    x.wrapping_mul(1664525).wrapping_add(1013904223)
}
fn fold(digest: u64, x: u64) -> u64 {
    digest.wrapping_mul(33).wrapping_add(x)
}

fn vector_work(n: usize, capacity: usize) -> u64 {
    let mut v = Vec::with_capacity(capacity);
    let (mut state, mut digest, mut pos) = (17, 0, 0);
    for _ in 0..n {
        state = next(state);
        v.push(state);
    }
    for _ in 0..n {
        pos = (5 * pos + 1) & (n - 1);
        digest = fold(digest, v[pos]);
    }
    while let Some(x) = v.pop() {
        digest = fold(digest, x);
    }
    digest
}

#[no_mangle]
pub extern "C" fn run_vector(n: usize) -> u64 { vector_work(n, 0) }
#[no_mangle]
pub extern "C" fn run_vector_reserved(n: usize) -> u64 { vector_work(n, n) }

#[no_mangle]
pub extern "C" fn run_deque(n: usize) -> u64 {
    let mut q = VecDeque::new();
    let (mut state, mut digest) = (17, 0);
    for _ in 0..n {
        state = next(state);
        q.push_back(state);
    }
    for _ in 0..n / 2 {
        digest = fold(digest, q.pop_front().unwrap());
    }
    for _ in 0..n {
        state = next(state);
        q.push_front(state);
    }
    while let Some(x) = q.pop_back() {
        digest = fold(digest, x);
    }
    digest
}

#[derive(Default)]
struct Mix(u64);
impl Hasher for Mix {
    fn write_u64(&mut self, mut x: u64) {
        x = (x ^ (x >> 30)).wrapping_mul(13787848793156543929);
        x = (x ^ (x >> 27)).wrapping_mul(10723151780598845931);
        self.0 = x ^ (x >> 31);
    }
    fn write(&mut self, bytes: &[u8]) {
        self.write_u64(u64::from_ne_bytes(bytes.try_into().unwrap()));
    }
    fn finish(&self) -> u64 { self.0 }
}

fn map_work(n: usize, capacity: usize) -> u64 {
    const STRIDE: u64 = 11400714819323198485;
    let mut m = HashMap::<u64, u64, BuildHasherDefault<Mix>>::with_capacity_and_hasher(capacity, Default::default());
    let (mut digest, mut pos) = (0, 0);
    for i in 0..n as u64 {
        let key = i.wrapping_mul(STRIDE);
        m.insert(key, key.wrapping_add(11));
    }
    for _ in 0..n {
        pos = (5 * pos + 1) & (n - 1);
        let key = (pos as u64).wrapping_mul(STRIDE);
        let value = m[&key];
        digest = fold(digest, value);
        m.insert(key, value ^ 255);
    }
    for i in 0..n as u64 {
        digest = fold(digest, m.remove(&i.wrapping_mul(STRIDE)).unwrap());
    }
    digest
}

#[no_mangle]
pub extern "C" fn run_map(n: usize) -> u64 { map_work(n, 0) }
#[no_mangle]
pub extern "C" fn run_map_reserved(n: usize) -> u64 { map_work(n, n) }
