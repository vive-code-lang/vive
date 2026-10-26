use std::collections::{HashMap, hash_map::Entry};
use std::hash::{BuildHasherDefault, Hash, Hasher};
#[path = "../owned-collections/word_hash.rs"]
mod word_hash;

#[derive(PartialEq, Eq)]
struct Pair(Box<[u64; 2]>);
impl Hash for Pair {
    fn hash<H: Hasher>(&self, h: &mut H) {
        h.write_u64(2);
        h.write_u64(self.0[0]);
        h.write_u64(self.0[1]);
    }
}
#[inline(never)]
fn pair(x: u64) -> Pair { Pair(Box::new([x, x ^ 90])) }
fn observe(h: u64, pair: &Pair) -> u64 {
    h.wrapping_mul(33).wrapping_add(pair.0[0]).wrapping_mul(33).wrapping_add(pair.0[1])
}
fn rank(n: u64, mode: u64, i: u64) -> u64 {
    if mode & 1 == 0 { i } else { (i.wrapping_mul(2654435761) + 109) & (n-1) }
}

fn run(n: u64, mode: u64, hits: u64, output: &mut u64) -> bool {
    let reserve = if mode & 2 == 0 { 0 } else { n as usize };
    let mut map = HashMap::<Pair,Pair,BuildHasherDefault<word_hash::WordHash>>
        ::with_capacity_and_hasher(reserve, Default::default());
    let mut h = 0;
    for i in 0..n {
        match map.entry(pair(rank(n,mode,i))) {
            Entry::Vacant(e) => { e.insert(pair(i)); }
            Entry::Occupied(_) => return false,
        }
    }
    for i in 0..n {
        let r = rank(n,mode,i) + if i % 4 < hits { 0 } else { n };
        match map.entry(pair(r)) {
            Entry::Occupied(mut e) => {
                h = observe(observe(h,e.key()),e.get());
                drop(e.insert(pair(n+i)));
            }
            Entry::Vacant(e) => h = observe(h,&e.into_key()),
        }
    }
    for i in 0..n {
        let q = pair(i);
        let Some((key,value)) = map.remove_entry(&q) else { return false; };
        drop(q);
        h = observe(observe(h,&key),&value);
    }
    *output = h;
    true
}

#[no_mangle]
pub extern "C" fn run_entry_hits(n: u64, mode: u64, output: &mut u64) -> bool { run(n,mode,3,output) }
#[no_mangle]
pub extern "C" fn run_entry_misses(n: u64, mode: u64, output: &mut u64) -> bool { run(n,mode,1,output) }
