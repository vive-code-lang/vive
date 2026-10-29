use std::collections::BTreeMap;
use std::io::{self, BufRead};

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut fields = line.split_whitespace().map(|s| s.parse::<u64>().unwrap());
        let n = fields.next().unwrap();
        let q = fields.next().unwrap();
        let mut lower: BTreeMap<_, _> = (0..n).map(|i| (2*i+1, 2*i+1)).collect();
        let mut upper = lower.split_off(&q);
        if fields.next().unwrap() != 0 {
            lower.insert(2*n+3, 2*n+3);
        }
        if fields.next().unwrap() != 0 {
            upper.insert(2*n+5, 2*n+5);
        }
        println!("{}", lower.len()*65536 + upper.len());
    }
}
