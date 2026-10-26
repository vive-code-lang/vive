use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hash, Hasher};

const PRIME: u64 = 1099511628211;
fn fold(state: u64, word: u64) -> u64 { (state ^ word).wrapping_mul(PRIME) }

#[derive(Default)]
struct PackedHasher { state: u64, len: usize }
impl Hasher for PackedHasher {
    // Hash for a byte slice writes its length prefix before its byte payload.
    fn write_usize(&mut self, len: usize) {
        self.len = len;
        self.state = fold(14695981039346656037, len.div_ceil(8) as u64);
    }
    fn write(&mut self, bytes: &[u8]) {
        let mut chunks = bytes.chunks_exact(8);
        for chunk in &mut chunks {
            self.state = fold(self.state, u64::from_be_bytes(chunk.try_into().unwrap()));
        }
        let tail = chunks.remainder();
        if !tail.is_empty() {
            let mut word = [0u8; 8];
            word[..tail.len()].copy_from_slice(tail);
            self.state = fold(self.state, u64::from_be_bytes(word));
        }
    }
    fn finish(&self) -> u64 {
        let mut h = fold(self.state, self.len as u64);
        h = (h ^ (h >> 30)).wrapping_mul(13787848793156543929);
        h = (h ^ (h >> 27)).wrapping_mul(10723151780598845931);
        h ^ (h >> 31)
    }
}

#[no_mangle]
pub unsafe extern "C" fn rust_lookup_hash(data: *const u8, len: usize) -> u64 {
    let mut h = PackedHasher::default();
    std::slice::from_raw_parts(data, len).hash(&mut h);
    h.finish()
}

fn records(mut wire: &[u8]) -> impl Iterator<Item = &[u8]> {
    std::iter::from_fn(move || {
        let (&len, body) = wire.split_first()?;
        let (key, rest) = body.split_at(len as usize);
        wire = rest;
        Some(key)
    })
}

fn add(h: u64, x: u64) -> u64 { h.wrapping_mul(33).wrapping_add(x) }
fn ends(h: u64, key: &[u8]) -> u64 {
    let h = add(h, key.len() as u64);
    if key.is_empty() { h } else { add(add(h, key[0] as u64), key[key.len()-1] as u64) }
}

#[no_mangle]
pub unsafe extern "C" fn vive_packed_map(
    keys: *const u8, len: usize, queries: *const u8, qlen: usize, reserve: usize, out: &mut u64,
) -> bool {
    let mut map = HashMap::<Box<[u8]>, Box<[u64; 2]>, BuildHasherDefault<PackedHasher>>
        ::with_capacity_and_hasher(reserve, Default::default());
    for (i, key) in records(std::slice::from_raw_parts(keys, len)).enumerate() {
        map.entry(key.into()).or_insert(Box::new([i as u64, i as u64 ^ 90]));
    }
    let mut h = 1;
    for query in records(std::slice::from_raw_parts(queries, qlen)) {
        h = match map.get_key_value(query) {
            Some((key, value)) => add(add(ends(h, key), value[0]), value[1]),
            None => add(h, 31),
        };
    }
    *out = h;
    true
}

#[no_mangle]
pub unsafe extern "C" fn vive_packed_set(
    keys: *const u8, len: usize, queries: *const u8, qlen: usize, reserve: usize, out: &mut u64,
) -> bool {
    let mut set = HashSet::<Box<[u8]>, BuildHasherDefault<PackedHasher>>
        ::with_capacity_and_hasher(reserve, Default::default());
    for key in records(std::slice::from_raw_parts(keys, len)) { set.insert(key.into()); }
    let mut h = 1;
    for query in records(std::slice::from_raw_parts(queries, qlen)) {
        h = match set.get(query) { Some(key) => ends(h, key), None => add(h, 31) };
    }
    *out = h;
    true
}
