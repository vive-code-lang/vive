use std::collections::VecDeque;
use std::io::{self, BufRead};

fn fold(h: u64, n: u64) -> u64 { h.wrapping_mul(33).wrapping_add(n) }

fn main() {
    for line in io::stdin().lock().lines() {
        let v: Vec<u64> = line.unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        let [cap, n, front, count, first, second] = v[..] else { unreachable!() };
        let mut q = VecDeque::with_capacity(cap as usize);
        for i in 0..n {
            let tag = i & 1;
            let item = (tag, Box::new([tag, tag ^ 90]));
            if i < front { q.push_front(item); } else { q.push_back(item); }
        }
        let mut h = 7;
        for (i, pos) in [first, second].into_iter().take(count as usize).enumerate() {
            let tag = (n + i as u64) & 1;
            let item = (tag, Box::new([tag, tag ^ 90]));
            let legal = pos <= q.len() as u64;
            h = fold(h, u64::from(legal));
            if legal { q.insert(pos as usize, item); }
            else { h = fold(fold(h, item.0), item.1[0]); }
        }
        for (tag, item) in q { h = fold(fold(h, tag), item[0]); }
        println!("{h}");
    }
}
