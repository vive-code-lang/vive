#![forbid(unsafe_code)]
use std::cell::Cell;
use std::io::{self, BufRead};

fn trace(n: usize, mode: u64, schedule: u64, wanted: u64) -> u64 {
    let items: Vec<Box<[u64; 2]>> = (0..n as u64).map(|i| Box::new([i, (i >> 1) & 3])).collect();
    let (events, selected) = (Cell::new(0), Cell::new(0));
    let record = |token| {
        if events.get() == wanted { selected.set(token); }
        events.set(events.get() + 1);
    };
    let mut calls = 0;
    let mut predicate = |left: &Box<[u64; 2]>, right: &Box<[u64; 2]>| {
        let yes = match mode {
            0 => true,
            1 => false,
            2 => left[1] == right[1],
            3 => left[1] <= right[1],
            _ => (calls + left[0] + 3 * right[0]) & 3 != 0,
        };
        record((1 << 60) | (left[0] << 17) | (right[0] << 1) | yes as u64);
        calls += 1;
        yes
    };
    if schedule == 4 {
        record((4 << 60) | items.is_sorted_by(&mut predicate) as u64);
    } else {
        let mut groups = items.chunk_by(&mut predicate);
        let mut turn = 0;
        loop {
            let (low, high) = groups.size_hint();
            record((3 << 60) | ((low as u64) << 16) | high.unwrap() as u64);
            let back = (schedule & 1) ^ ((schedule >> 1) & turn & 1);
            let chunk = if back == 0 { groups.next() } else { groups.next_back() };
            let Some(chunk) = chunk else { break };
            record((2 << 60) | (chunk[0][0] << 16) | (chunk.last().unwrap()[0] + 1));
            turn += 1;
        }
    }
    selected.get()
}

fn main() {
    for line in io::stdin().lock().lines() {
        let values: Vec<u64> = line.unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        let [n, mode, schedule, wanted] = values[..] else { unreachable!() };
        println!("{}", trace(n as usize, mode, schedule, wanted));
    }
}
