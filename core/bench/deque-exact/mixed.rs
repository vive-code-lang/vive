use std::{collections::VecDeque, io::{self, BufRead}};

fn main() {
    for row in io::stdin().lock().lines() {
        let args: Vec<usize> = row.unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        let [n, cap, pivot, extra, mode] = args[..] else { panic!() };
        let mut q = VecDeque::with_capacity(cap);
        for i in (0..pivot).rev() { q.push_front(i); }
        q.extend(pivot..n);
        q.try_reserve_exact(extra).unwrap();
        let actual = q.capacity();
        match mode {
            0 => q.resize(actual, 1000),
            1 => q.resize(actual + 2, 1000),
            2 => { while q.len() < actual + 2 { q.push_back(1000); } }
            3 => {
                q.resize(actual, 1000);
                q.resize(n / 2, 1000);
                q.shrink_to_fit();
                q.resize(actual + 2, 1001);
            }
            _ => unreachable!(),
        }
        let key = n / 2;
        let pos = q.partition_point(|x| *x < key);
        let found = q.binary_search(&key).is_ok();
        print!("{} {actual} {}", q.len() << 3 | 1, pos << 1 | usize::from(found));
        while let Some(item) = q.pop_front() { print!(" {item}"); }
        println!();
    }
}
