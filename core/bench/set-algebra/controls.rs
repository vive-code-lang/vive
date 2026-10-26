use std::collections::HashSet;
use std::hash::{BuildHasherDefault, Hash, Hasher};

struct WordHash(u64);
impl Default for WordHash {
    fn default() -> Self { Self(14695981039346656037) }
}
impl Hasher for WordHash {
    fn write_u64(&mut self, w: u64) { self.0 = (self.0 ^ w).wrapping_mul(1099511628211); }
    fn write(&mut self, bytes: &[u8]) { for &b in bytes { self.write_u64(u64::from(b)); } }
    fn finish(&self) -> u64 {
        let mut h = (self.0 ^ (self.0 >> 30)).wrapping_mul(13787848793156543929);
        h = (h ^ (h >> 27)).wrapping_mul(10723151780598845931);
        h ^ (h >> 31)
    }
}
#[derive(PartialEq, Eq)]
struct Key(Box<[u64]>);
impl Hash for Key {
    fn hash<H: Hasher>(&self, h: &mut H) {
        h.write_u64(self.0.len() as u64);
        for &w in self.0.iter() { h.write_u64(w); }
    }
}
type Set = HashSet<Key, BuildHasherDefault<WordHash>>;
fn fill(n: u64, start: u64) -> Set {
    let mut set = Set::with_capacity_and_hasher(n as usize,Default::default());
    for i in 0..n {
        let k = ((i.wrapping_mul(2654435761).wrapping_add(109)) & (n-1)) + start;
        set.insert(Key(Box::new([k,k ^ 90])));
    }
    set
}
fn observe<'a>(iter: impl Iterator<Item=&'a Key>) -> u64 {
    let (mut sum,mut bits,mut count) = (0u64,0u64,0u64);
    for k in iter {
        let score = k.0[0].wrapping_mul(257).wrapping_add(k.0[1]);
        sum = sum.wrapping_add(score);
        bits ^= score;
        count += 1;
    }
    sum.wrapping_mul(33).wrapping_add(bits).wrapping_mul(33).wrapping_add(count)
}
#[no_mangle]
pub extern "C" fn run_algebra_owners(n: u64, mode: u64, out: &mut u64) -> bool {
    let a = fill(n,0);
    let offset = if mode & 4 == 0 { n/8 } else { n-n/8 };
    let b = fill(n,offset);
    *out = match mode & 3 {
        0 => observe(a.union(&b)), 1 => observe(a.intersection(&b)),
        2 => observe(a.difference(&b)), _ => observe(a.symmetric_difference(&b)),
    };
    true
}
