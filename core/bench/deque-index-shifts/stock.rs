use std::collections::VecDeque;
use std::io::{self, BufRead};

fn fold(h: u64, x: u64) -> u64 { h.wrapping_mul(33).wrapping_add(x) }

fn main() {
    for line in io::stdin().lock().lines() {
        let v: Vec<u64> = line.unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        let [cap, n, front, count, first, second] = v[..] else { unreachable!() };
        let mut q = VecDeque::with_capacity(cap as usize);
        for id in 0..n {
            let tag = id & 1;
            let item = (tag, Box::new([tag, tag ^ 90]));
            if id < front { q.push_front(item); } else { q.push_back(item); }
        }
        let mut h = 7;
        for index in [first, second].into_iter().take(count as usize) {
            let removed = q.remove(index as usize);
            h = fold(h, u64::from(removed.is_some()));
            if let Some((tag, item)) = removed { h = fold(fold(h, tag), item[0]); }
        }
        for (tag, item) in q { h = fold(fold(h, tag), item[0]); }
        println!("{h}");
    }
}
