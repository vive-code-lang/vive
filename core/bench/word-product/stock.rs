use std::io::{self, BufRead};

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let (a, b) = line.split_once(' ').unwrap();
        let a: u64 = a.parse().unwrap();
        let b: u64 = b.parse().unwrap();
        let product = u128::from(a) * u128::from(b);
        println!("{} {}", product >> 64, product as u64);
    }
}
