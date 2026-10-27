use std::collections::LinkedList;
use std::io::{self, BufRead};

fn fold(h: u64, word: u64) -> u64 { h.wrapping_mul(33).wrapping_add(word) }
fn settle(h: u64, id: u64) -> u64 { fold(fold(fold(h, id), id), id ^ 90) }

fn walk(n: u64, turns: u64, plan: u64, mode: u64, disposable: bool) -> u64 {
    let mut list: LinkedList<_> = (0..n).collect();
    for _ in 0..turns {
        let Some(item) = list.pop_front() else { break };
        list.push_back(item);
    }
    if !disposable { list.push_back(n); }
    let mut iter = list.into_iter();
    let mut sides = plan >> 5;
    let mut h = if disposable { 13 } else { 7 };
    for _ in 0..(plan & 31) {
        if !disposable { h = fold(h, iter.len() as u64); }
        let next = if sides & 1 == 0 { iter.next() } else { iter.next_back() };
        sides >>= 1;
        h = match next {
            Some(item) if !disposable => settle(h, item),
            Some(item) => fold(h, item),
            None => fold(h, 255),
        };
    }
    h = fold(h, iter.len() as u64);
    if disposable { return h; }
    if mode & 1 == 0 {
        h = fold(h, iter.len() as u64);
        for item in iter.rev() { h = settle(h, item); }
    } else {
        for item in iter { h = settle(h, item); }
    }
    h
}

fn main() {
    let disposable = std::env::args().nth(1).unwrap() == "dispose_trace";
    for line in io::stdin().lock().lines() {
        let a: Vec<u64> = line.unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        println!("{}", walk(a[0], a[1], a[2], a[3], disposable));
    }
}
