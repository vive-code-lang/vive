use std::collections::VecDeque;
use std::hash::Hasher;
#[path = "../owned-collections/word_hash.rs"]
mod word_hash;
use word_hash::WordHash;

fn walk<T>(n: u64, mode: u64, make: impl Fn(u64) -> T, fingerprint: impl Fn(&T) -> u64) -> u64 {
    let mut v = VecDeque::with_capacity(n as usize);
    for i in 0..n { v.push_back(make(i.wrapping_mul(2654435761).wrapping_add(109))); }
    if mode != 0 {
        for _ in 0..n / 4 {
            let x = v.pop_front().unwrap();
            v.push_back(x);
        }
    }
    let mut iter = v.into_iter();
    let mut h = 7u64;
    for i in 0..if mode >= 4 { n / 4 } else { n } {
        let x = if mode == 3 || (mode != 2 && i & 1 != 0) {
            iter.next_back()
        } else { iter.next() }.unwrap();
        h = h.wrapping_mul(33).wrapping_add(fingerprint(&x));
    }
    h = h.wrapping_mul(33).wrapping_add(iter.len() as u64);
    if mode == 5 {
        let mut remaining: VecDeque<T> = iter.collect();
        while let Some(x) = remaining.pop_back() {
            h = h.wrapping_mul(33).wrapping_add(fingerprint(&x));
        }
    }
    h
}

#[no_mangle]
pub extern "C" fn run_ring_words(n: u64, mode: u64, out: &mut u64) -> bool {
    *out = walk(n, mode, |i| i, |x| {
        let mut h = WordHash::default();
        h.write_u64(*x);
        h.finish()
    });
    true
}

#[no_mangle]
pub extern "C" fn run_ring_owners(n: u64, mode: u64, out: &mut u64) -> bool {
    *out = walk(n, mode, |i| Box::<[u64]>::from([i, i ^ 90]), |x| {
        let mut h = WordHash::default();
        h.write_u64(x.len() as u64);
        for &w in x.iter() { h.write_u64(w); }
        h.finish()
    });
    true
}
