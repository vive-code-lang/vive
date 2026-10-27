use std::collections::BTreeSet;
use std::io::{self, BufRead};

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let input: Vec<u64> = line.split_whitespace().map(|s| s.parse().unwrap()).collect();
        let [n, m, x, y, alias] = input[..] else { unreachable!() };
        let left: BTreeSet<_> = (0..n).map(|i| x.wrapping_add(i)).collect();
        let right: BTreeSet<_> = (0..m).map(|i| y.wrapping_add(i)).collect();
        let other = if alias == 0 { &right } else { &left };
        match left.union(other).next() {
            Some(item) => {
                let from_left = left.first().is_some_and(|first| std::ptr::eq(first, item));
                println!("1 {item} {}", if from_left { 1 } else { 2 });
            }
            None => println!("0 0 0"),
        }
    }
}
