use std::collections::VecDeque;
use std::io::{self, BufRead};

fn run(n: usize, front: usize, mode: u64, left: usize, right: usize) -> u64 {
    let mut q = VecDeque::with_capacity(n);
    for id in 0..n as u64 {
        let item = (id, Box::new([id, id ^ 90]));
        if (id as usize) < front { q.push_front(item); } else { q.push_back(item); }
    }
    let mut removed = None;
    let valid = match mode {
        0 if left < n && right < n => { q.swap(left, right); true }
        0 => false,
        1 => { removed = q.swap_remove_front(left); removed.is_some() }
        _ => { removed = q.swap_remove_back(left); removed.is_some() }
    };
    removed.into_iter().chain(q).fold(7 * 33 + u64::from(valid), |h, (tag, payload)| {
        h.wrapping_mul(33).wrapping_add(tag).wrapping_mul(33).wrapping_add(payload[0])
    })
}

fn main() {
    for line in io::stdin().lock().lines() {
        let words: Vec<u64> = line.unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        println!("{}", run(words[1] as usize, words[2] as usize, words[3], words[4] as usize, words[5] as usize));
    }
}
