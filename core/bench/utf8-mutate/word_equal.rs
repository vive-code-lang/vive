use std::io::{self, BufRead};

fn cells(n: usize, different: bool) -> Vec<u64> {
    (0..n).map(|i| {
        let value = if i % 2 == 0 { 1 << 63 } else { u64::MAX };
        value ^ u64::from(different && i == 4)
    }).collect()
}

fn section(data: &[u64], first: usize, len: usize) -> Option<&[u64]> {
    data.get(first..first.checked_add(len)?)
}

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let words: Vec<_> = line.split_whitespace().map(|s| s.parse::<usize>().unwrap()).collect();
        let [mode, a, n, b, m, denied] = words[..] else { panic!("invalid history") };
        let size = if mode == 3 { 0 } else { 9 };
        let normal_attempts = if size == 0 { 0 } else if mode == 0 { 1 } else { 2 };
        let mut attempts = normal_attempts;
        let answer = if denied < normal_attempts {
            attempts = denied + 1;
            None
        } else {
            let left = cells(size, false);
            let right = cells(size, mode == 2);
            let other = if mode == 0 { &left } else { &right };
            section(&left, a, n).zip(section(other, b, m)).map(|(x,y)| u64::from(x == y))
        };
        println!("{} {} {}", u8::from(answer.is_some()), attempts, answer.unwrap_or(u64::MAX));
    }
}
