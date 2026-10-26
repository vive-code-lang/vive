use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::ops::Deref;

#[path = "../owned-collections/word_hash.rs"]
mod word_hash;
type State = BuildHasherDefault<word_hash::WordHash>;

#[derive(PartialEq, Eq)]
struct Key(Box<[u64]>);

impl Deref for Key {
    type Target = [u64];
    fn deref(&self) -> &[u64] { &self.0 }
}

impl Hash for Key {
    fn hash<H: Hasher>(&self, h: &mut H) {
        h.write_u64(self.len() as u64);
        for &word in self.iter() { h.write_u64(word); }
    }
}

type LookupMap = HashMap<Key, Key, State>;
type LookupSet = HashSet<Key, State>;
fn pair(x: u64) -> Key { Key(Box::new([x, x ^ 90])) }

include!("../borrowed_lookup/control_body.rs");
