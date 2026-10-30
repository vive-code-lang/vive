use std::collections::{BTreeMap, HashMap};
use std::hash::BuildHasher;
use std::io::Write;

pub fn fill<S: BuildHasher>(keys: &[u8], queries: &[u8], frame: &mut [u8], state: S) -> usize {
    let mut hashed = HashMap::with_capacity_and_hasher(keys.len(), state);
    let mut sorted = BTreeMap::new();
    let cap = frame.len();
    let mut out = frame;
    for (i, &key) in keys.iter().enumerate() {
        let h = hashed.entry(key);
        let t = sorted.entry(key);
        let fresh_h = matches!(h, std::collections::hash_map::Entry::Vacant(_));
        let fresh_t = matches!(t, std::collections::btree_map::Entry::Vacant(_));
        h.or_insert(i as u64);
        t.or_insert(i as u64);
        out.write_all(&[fresh_h as u8, fresh_t as u8]).unwrap();
    }
    for key in queries {
        out.write_all(&hashed.get(key).copied().unwrap_or(u64::MAX).to_le_bytes()).unwrap();
        out.write_all(&sorted.get(key).copied().unwrap_or(u64::MAX).to_le_bytes()).unwrap();
    }
    while let Some((key, value)) = sorted.pop_first() {
        out.write_all(&[key]).unwrap();
        out.write_all(&value.to_le_bytes()).unwrap();
    }
    cap - out.len()
}
