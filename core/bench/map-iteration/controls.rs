use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};
#[path = "../owned-collections/word_hash.rs"]
mod word_hash;

fn hash(words: &[u64]) -> u64 {
    let mut h = word_hash::WordHash::default();
    for &x in words { h.write_u64(x); }
    h.finish()
}

fn walk<T>(n: u64, mode: u64, out: &mut u64, make: impl Fn(u64) -> T,
           inspect: impl Fn(&T) -> u64) -> bool {
    let reserve = if mode < 2 { n } else { 8 * n };
    let mut map = HashMap::<u64, T, BuildHasherDefault<word_hash::WordHash>>
        ::with_capacity_and_hasher(reserve as usize, Default::default());
    for i in 0..n { map.insert(i.wrapping_mul(2654435761).wrapping_add(109), make(i)); }
    let mut sum: u64 = 0;
    let mut fold = |k: u64, v: &T| {
        sum = sum.wrapping_add(k.wrapping_add(1).wrapping_mul(inspect(v)));
    };
    if mode & 1 == 0 {
        for (&k, v) in &map { fold(k, v); }
    } else {
        for (k, v) in map { fold(k, &v); }
    }
    *out = sum;
    true
}

#[no_mangle]
pub extern "C" fn run_iter_words(n: u64, mode: u64, out: &mut u64) -> bool {
    walk(n, mode, out, |i| i, |x| hash(&[*x]))
}

#[no_mangle]
pub extern "C" fn run_iter_owners(n: u64, mode: u64, out: &mut u64) -> bool {
    walk(n, mode, out, |i| Box::<[u64]>::from([i, i ^ 90]), |x| hash(&[2, x[0], x[1]]))
}
