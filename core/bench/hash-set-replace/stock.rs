use std::collections::HashSet;
use std::io::{self, BufRead};

fn key(id: u64) -> Box<[u64]> {
    Box::from([id, id ^ 90])
}

fn trace(n: u64, reserve: u64, hole: u64, base: u64, stride: u64, rounds: u64) -> u64 {
    let mut set = HashSet::with_capacity(reserve as usize);
    for i in 0..n {
        assert!(set.insert(key(2*i)));
    }
    if hole < n {
        let value = key(2*hole);
        assert_eq!(set.take(&value), Some(value));
    }
    let mut h = 7u64;
    let mut id = base;
    for _ in 0..rounds {
        let value = key(id);
        let new = value.as_ptr();
        let old = set.get(&value).map(|x| x.as_ptr());
        let returned = set.replace(value);
        assert_eq!(returned.as_ref().map(|x| x.as_ptr()), old);
        let query = [id, id ^ 90];
        assert_eq!(set.get(&query[..]).unwrap().as_ptr(), new);
        let kind = if old.is_some() { 2 } else { 1 };
        h = h.wrapping_mul(33).wrapping_add(kind).wrapping_mul(33).wrapping_add(id);
        id = id.wrapping_add(stride);
    }
    h = h.wrapping_mul(33).wrapping_add(set.len() as u64);
    h.wrapping_mul(33).wrapping_add(set.into_iter().fold(0u64, |a, x| a.wrapping_add(x[0])))
}

fn main() {
    for line in io::stdin().lock().lines() {
        let args: Vec<u64> = line.unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        let [n,reserve,hole,base,stride,rounds] = args[..] else { panic!() };
        println!("{}",trace(n,reserve,hole,base,stride,rounds));
    }
}
