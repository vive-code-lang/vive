use std::collections::{BTreeMap, HashMap};
use std::io::{self, BufRead};

fn unhex(s: &str) -> Vec<u8> {
    if s == "-" { return vec![]; }
    s.as_bytes().chunks_exact(2).map(|pair| {
        u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap()
    }).collect()
}

fn main() {
    for line in io::stdin().lock().lines().map(Result::unwrap) {
        let (keys, queries) = line.split_once(' ').unwrap();
        let mut hashed = HashMap::new();
        let mut sorted = BTreeMap::new();
        let mut frame = Vec::new();
        for (i,key) in unhex(keys).into_iter().enumerate() {
            let h = hashed.entry(key);
            frame.push(matches!(h, std::collections::hash_map::Entry::Vacant(_)) as u8);
            h.or_insert(i as u64);
            let t = sorted.entry(key);
            frame.push(matches!(t, std::collections::btree_map::Entry::Vacant(_)) as u8);
            t.or_insert(i as u64);
        }
        for key in unhex(queries) {
            frame.extend_from_slice(&hashed.get(&key).copied().unwrap_or(u64::MAX).to_le_bytes());
            frame.extend_from_slice(&sorted.get(&key).copied().unwrap_or(u64::MAX).to_le_bytes());
        }
        while let Some((key,value)) = sorted.pop_first() {
            frame.push(key);
            frame.extend_from_slice(&value.to_le_bytes());
        }
        print!("{} ",frame.len());
        for b in frame { print!("{b:02x}"); }
        println!();
    }
}
