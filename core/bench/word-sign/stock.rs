use std::io::{self, BufRead};

fn extend(raw: u64, width: u64) -> Option<u64> {
    if width > 64 { return None; }
    if width == 0 { return Some(0); }
    let modulus = 1_i128 << width;
    let field = i128::from(raw) % modulus;
    Some((if field >= modulus / 2 { field - modulus } else { field }) as u64)
}

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let (raw, width) = line.split_once(' ').unwrap();
        match extend(raw.parse().unwrap(), width.parse().unwrap()) {
            Some(v) => println!("1 {v}"),
            None => println!("0 37"),
        }
    }
}
