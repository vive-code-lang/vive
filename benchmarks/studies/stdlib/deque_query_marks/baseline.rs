use std::collections::VecDeque;
use std::io::{self, Write};

unsafe extern "C" { fn query_meter(active: u64) -> bool; }

fn main() {
    let mut args = std::env::args().skip(2).map(|v| v.parse::<u64>().unwrap());
    let [n, pivot, needle, projected] = std::array::from_fn(|_| args.next().unwrap());
    let mut ring = VecDeque::new();
    for i in 0..n {
        if i < pivot { ring.push_front(pivot-i-1); } else { ring.push_back(i); }
    }
    let mut calls = 0;
    unsafe { query_meter(1); }
    let code = if projected == 0 {
        u64::from(ring.contains(&needle))
    } else {
        let index = ring.partition_point(|id| { calls += 1; (*id >> 2) < needle });
        let found = ring.get(index).is_some_and(|id| { calls += 1; (*id >> 2) == needle });
        2 * index as u64 + u64::from(found)
    };
    unsafe { query_meter(0); }
    let mut stdout = io::stdout().lock();
    for word in [code,calls].into_iter().chain(ring).chain([u64::MAX]) {
        stdout.write_all(&word.to_le_bytes()).unwrap();
    }
}
