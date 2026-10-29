use std::{cmp::Ordering, collections::VecDeque, io::{self, BufRead}};

struct Entry { key: u64, payload: Box<[u64]> }

fn main() {
    for line in io::stdin().lock().lines() {
        let args: Vec<u64> = line.unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        let [n, pivot, needle, mode] = args[..] else { panic!() };
        let cap = if n == 0 { 0 } else { n.next_power_of_two() as usize };
        let mut ring = VecDeque::with_capacity(cap);
        let item = |id: u64| {
            let key = (id >> 2) << 1;
            Entry { key: if mode == 1 { u64::MAX - key } else { key }, payload: vec![id,id^90].into_boxed_slice() }
        };
        for id in (0..pivot).rev() { ring.push_front(item(id)); }
        for id in pivot..n { ring.push_back(item(id)); }
        let (front, back) = ring.as_slices();
        assert_eq!(front.len() as u64, if pivot == 0 { n } else { pivot });
        let mut trace = Vec::new();
        let mut record = |id, order: Ordering| {
            let code = match order { Ordering::Less => 0, Ordering::Equal => 1, Ordering::Greater => 2 };
            trace.push(4 * id + code + 1);
        };
        let result = match mode {
            2 => ring.binary_search_by_key(&needle, |v| {
                let key = v.key >> 1;
                record(v.payload[0], key.cmp(&needle));
                key
            }),
            3 => Err(ring.partition_point(|v| {
                let before = v.key < needle;
                record(v.payload[0], if before { Ordering::Less } else { Ordering::Greater });
                before
            })),
            _ => {
                let mut calls = 0;
                ring.binary_search_by(|v| {
                    let order = match mode {
                        1 => (u64::MAX - needle).cmp(&v.key),
                        5 if calls % 2 == 0 => Ordering::Greater,
                        5 => Ordering::Less,
                        _ => v.key.cmp(&needle),
                    };
                    calls += 1;
                    record(v.payload[0], order);
                    order
                })
            }
        };
        let pos = match result { Ok(index) => 2*index + 1, Err(index) => 2*index };
        print!("{} {} {}", front.len(), back.len(), (pos << 16) | trace.len());
        for token in trace { print!(" {token}"); }
        println!();
    }
}
