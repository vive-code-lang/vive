use std::collections::VecDeque;
use std::io::{self, BufRead};
use std::panic::{catch_unwind, AssertUnwindSafe};

fn fold(h: u64, v: u64) -> u64 {
    h.wrapping_mul(33).wrapping_add(v)
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let values: Vec<u64> = line.unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        let [capacity, n, front, start, stop, mode] = values[..] else { unreachable!() };
        let mut q = VecDeque::with_capacity(capacity as usize);
        for id in 0..n {
            let item = Box::new([id, id ^ 90]);
            if id < front { q.push_front(item); } else { q.push_back(item); }
        }
        let range = catch_unwind(AssertUnwindSafe(|| q.range(start as usize..stop as usize)));
        let mut h = fold(7, u64::from(range.is_ok()));
        let mut ids = Vec::new();
        if let Ok(mut iter) = range {
            let mut back = mode & 1 != 0;
            loop {
                h = fold(h, iter.len() as u64);
                let item = if back { iter.next_back() } else { iter.next() };
                let Some(item) = item else { break };
                h = fold(fold(h, item[0]), item[1]);
                ids.push(item[0].to_string());
                if mode >= 2 { back = !back; }
            }
        }
        println!("{}|{}", h, ids.join(" "));
    }
}
