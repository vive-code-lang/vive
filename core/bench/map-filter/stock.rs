use std::collections::HashMap;
use std::hash::Hash;
use std::io::{self, BufRead};

trait Item: Hash + Eq {
    fn new(tag: u64) -> Self;
    fn tag(&self) -> u64;
    fn edit(&mut self, tag: u64);
    fn address(&self) -> usize;
}
impl Item for u64 {
    fn new(tag: u64) -> Self { tag }
    fn tag(&self) -> u64 { *self }
    fn edit(&mut self, tag: u64) { *self = tag; }
    fn address(&self) -> usize { 0 }
}
impl Item for Box<[u64]> {
    fn new(tag: u64) -> Self { vec![tag, tag ^ 90].into_boxed_slice() }
    fn tag(&self) -> u64 { assert_eq!(self[1], self[0] ^ 90); self[0] }
    fn edit(&mut self, tag: u64) { self[0] = tag; self[1] = tag ^ 90; }
    fn address(&self) -> usize { self.as_ptr() as usize }
}

fn selected(id: u64, predicate: u64) -> bool {
    match predicate { 0 => false, 1 => true, 2 => id % 2 == 0, x => id == x - 3 }
}

fn trial<P: Item>(cap: usize, n: u64, salt: u64, predicate: u64, limit: usize, change: u64, retain: bool) -> [u64; 4] {
    let mut map = HashMap::with_capacity(cap);
    let mut originals = Vec::new();
    let mut replacement = vec![0; n as usize];
    for id in 0..n {
        let key = P::new((id << 6) | salt);
        let value = P::new(id ^ 256);
        originals.push((key.address(), value.address()));
        assert!(map.insert(key, value).is_none());
    }
    let (mut visited, mut removed, mut changed) = (0, 0, 0);
    let mut visit = |key: &P, value: &mut P| {
        let id = key.tag() >> 6;
        let bit = 1 << id;
        assert_eq!(key.tag() & 63, salt);
        assert_eq!(visited & bit, 0);
        assert_eq!(value.tag(), id ^ 256);
        assert_eq!((key.address(), value.address()), originals[id as usize]);
        visited |= bit;
        if change != 0 {
            if change == 1 {
                value.edit(id ^ 512);
                assert_eq!(value.address(), originals[id as usize].1);
            } else {
                *value = P::new(id ^ 512);
                replacement[id as usize] = value.address();
                if value.address() != 0 { assert_ne!(value.address(), originals[id as usize].1); }
            }
            changed |= bit;
        }
        selected(id, predicate)
    };
    if retain {
        map.retain(|key, value| {
            let remove = visit(key, value);
            if remove { removed |= 1 << (key.tag() >> 6); }
            !remove
        });
    } else {
        for (key, value) in map.extract_if(&mut visit).take(limit) {
            let id = key.tag() >> 6;
            assert_eq!(value.tag(), id ^ if change == 0 { 256 } else { 512 });
            assert_eq!(key.address(), originals[id as usize].0);
            removed |= 1 << id;
        }
    }
    let mut remaining = 0;
    for (key, value) in &map {
        let id = key.tag() >> 6;
        let bit = 1 << id;
        remaining |= bit;
        assert_eq!(key.address(), originals[id as usize].0);
        assert_eq!(value.tag(), id ^ if changed & bit == 0 { 256 } else { 512 });
        let expected = if changed & bit != 0 && change == 2 { replacement[id as usize] } else { originals[id as usize].1 };
        assert_eq!(value.address(), expected);
    }
    assert_eq!(removed ^ remaining, (1 << n) - 1);
    [visited, removed, changed, remaining]
}

fn main() {
    for line in io::stdin().lock().lines() {
        let a: Vec<u64> = line.unwrap().split_whitespace().map(|x| x.parse().unwrap()).collect();
        for retain in [false, true] {
            let result = if a[0] == 0 {
                trial::<u64>(a[1] as usize, a[2], a[3], a[4], a[5] as usize, a[6], retain)
            } else {
                trial::<Box<[u64]>>(a[1] as usize, a[2], a[3], a[4], a[5] as usize, a[6], retain)
            };
            print!("{} {} {} {} ", result[0], result[1], result[2], result[3]);
        }
        println!();
    }
}
