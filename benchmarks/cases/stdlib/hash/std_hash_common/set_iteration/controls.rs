use std::collections::HashSet;
use std::hash::{BuildHasherDefault, Hash, Hasher};

#[path = "../owned-collections/word_hash.rs"]
mod word_hash;
use word_hash::WordHash;

#[derive(Eq, PartialEq)]
struct Key(Box<[u64]>);

impl Hash for Key {
    fn hash<H: Hasher>(&self, h: &mut H) {
        h.write_u64(self.0.len() as u64);
        for &word in self.0.iter() { h.write_u64(word); }
    }
}

fn walk<K: Hash + Eq>(n: u64, mode: u64, make: impl Fn(u64) -> K) -> u64 {
    let capacity = if mode < 2 { n } else { 8*n };
    let mut set = HashSet::<K, BuildHasherDefault<WordHash>>::with_capacity_and_hasher(
        capacity as usize, Default::default());
    let key = |i: u64| make(i.wrapping_mul(2654435761).wrapping_add(109));
    for i in 0..n { set.insert(key(i)); }
    if mode >= 2 {
        for i in 0..n {
            if i & 3 != 0 { drop(set.take(&key(i)).expect("resident")); }
        }
    }
    let mut sum = 0u64;
    let mut observe = |k: &K| {
        let mut h = WordHash::default();
        k.hash(&mut h);
        sum = sum.wrapping_add(h.finish());
    };
    if mode & 1 == 0 {
        for k in &set { observe(k); }
    } else {
        for k in set { observe(&k); }
    }
    sum
}

#[no_mangle]
pub extern "C" fn run_set_words(n: u64, mode: u64, out: &mut u64) -> bool {
    *out = walk(n, mode, |i| i); true
}
#[no_mangle]
pub extern "C" fn run_set_owners(n: u64, mode: u64, out: &mut u64) -> bool {
    *out = walk(n, mode, |i| Key(Box::new([i, i ^ 90]))); true
}
