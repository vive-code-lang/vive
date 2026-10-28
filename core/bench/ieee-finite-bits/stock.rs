#![forbid(unsafe_code)]
use std::io::{self, BufRead};

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let (width, encoding) = line.split_once(' ').unwrap();
        let bits: u64 = encoding.parse().unwrap();
        let finite = match width {
            "32" => f32::from_bits(bits as u32).is_finite(),
            "64" => f64::from_bits(bits).is_finite(),
            _ => unreachable!(),
        };
        println!("{}", u8::from(finite));
    }
}
