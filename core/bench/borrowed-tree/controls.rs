use std::collections::{BTreeMap, BTreeSet};

type Key = Box<[u64]>;
type LookupMap = BTreeMap<Key, Key>;
type LookupSet = BTreeSet<Key>;

fn pair(x: u64) -> Key { Box::new([x, x ^ 90]) }

include!("../borrowed_lookup/control_body.rs");
