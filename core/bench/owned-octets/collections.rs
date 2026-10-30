mod collection_history;
use std::collections::hash_map::RandomState;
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
        let keys = unhex(keys);
        let queries = unhex(queries);
        let cap = 2 * keys.len() + 16 * queries.len() + 9 * keys.len().min(256);
        let mut frame = vec![165; cap];
        let n = collection_history::fill(&keys, &queries, &mut frame, RandomState::new());
        assert!(frame[n..].iter().all(|&b| b == 165));
        print!("{n} ");
        for &byte in &frame[..n] { print!("{byte:02x}"); }
        println!();
    }
}
