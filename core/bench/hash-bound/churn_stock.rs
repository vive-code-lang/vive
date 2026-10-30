use std::alloc::{GlobalAlloc, Layout, System};
use std::collections::HashMap;
use std::hash::{BuildHasher, Hasher};
use std::io::{self, BufRead};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};

struct Count;
static ACTIVE: AtomicBool = AtomicBool::new(false);
static ATTEMPTS: AtomicUsize = AtomicUsize::new(0);
fn attempt() {
    if ACTIVE.load(Relaxed) { ATTEMPTS.fetch_add(1, Relaxed); }
}
unsafe impl GlobalAlloc for Count {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 { attempt(); System.alloc(layout) }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 { attempt(); System.alloc_zeroed(layout) }
    unsafe fn realloc(&self, p: *mut u8, layout: Layout, n: usize) -> *mut u8 {
        attempt(); System.realloc(p, layout, n)
    }
    unsafe fn dealloc(&self, p: *mut u8, layout: Layout) { System.dealloc(p, layout) }
}
#[global_allocator]
static ALLOCATOR: Count = Count;

#[derive(Clone, Copy)]
struct Policy { mode: u64, seed: u64 }
impl Hasher for Policy {
    fn write(&mut self, bytes: &[u8]) {
        for b in bytes {
            self.seed = (self.seed ^ u64::from(*b)).rotate_left(9).wrapping_mul(1099511628211);
        }
    }
    fn write_u64(&mut self, key: u64) {
        match self.mode {
            0 => self.write(&key.to_le_bytes()),
            1 => self.seed = 31,
            2 => self.seed = key & 3,
            _ => unreachable!(),
        }
    }
    fn finish(&self) -> u64 { self.seed }
}
impl BuildHasher for Policy {
    type Hasher = Self;
    fn build_hasher(&self) -> Self { *self }
}

fn insert(map: &mut HashMap<u64, u64, Policy>, key: u64) {
    assert_eq!(map.insert(key, key.wrapping_mul(17).wrapping_add(39)), None);
}
fn take(map: &mut HashMap<u64, u64, Policy>, rank: u64, digest: &mut u64) {
    let (&found, &seen) = map.get_key_value(&rank).unwrap();
    let (key, value) = map.remove_entry(&rank).unwrap();
    assert_eq!((key, value), (found, seen));
    *digest = digest.wrapping_mul(33).wrapping_add(key).wrapping_mul(33).wrapping_add(value);
}
fn churn(n: u64, rounds: u64, policy: Policy) -> (u64, usize) {
    let mut map = HashMap::with_hasher(policy);
    map.reserve(n as usize);
    assert!(map.capacity() >= n as usize);
    let mut digest = 7;
    ATTEMPTS.store(0, Relaxed);
    ACTIVE.store(true, Relaxed);
    for wave in 0..rounds {
        let base = wave * (2*n + 1);
        for i in 0..n { insert(&mut map, base+i); }
        for i in (0..n).step_by(2) { take(&mut map, base+i, &mut digest); }
        for i in (0..n).step_by(2) { insert(&mut map, base+n+i); }
        for i in 0..n {
            take(&mut map, base+i+if i % 2 == 0 { n } else { 0 }, &mut digest);
        }
        assert!(map.is_empty());
    }
    ACTIVE.store(false, Relaxed);
    (digest, ATTEMPTS.load(Relaxed))
}
fn main() {
    let mode = std::env::args().nth(1).unwrap().parse().unwrap();
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut row = line.split_whitespace().map(|w| w.parse::<u64>().unwrap());
        let (n, rounds, seed) = (row.next().unwrap(), row.next().unwrap(), row.next().unwrap());
        let (digest, allocations) = churn(n, rounds, Policy { mode, seed });
        println!("{digest} {allocations}");
    }
}
