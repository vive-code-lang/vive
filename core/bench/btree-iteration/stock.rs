mod trace;
use std::io::{self,BufRead};

fn decode(hex: &str) -> Vec<u8> {
    if hex == "-" { return Vec::new(); }
    (0..hex.len()).step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i+2],16).unwrap()).collect()
}

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut args = line.split_ascii_whitespace();
        let is_set = args.next().unwrap() == "1";
        let fork: usize = args.next().unwrap().parse().unwrap();
        let _deny = args.next().unwrap();
        let keys = decode(args.next().unwrap());
        let plan = decode(args.next().unwrap());
        let mut output = vec![0u8; (plan.len()+1)*8];
        for clone_ok in [true, false] {
            trace::trace(is_set,&keys,&plan,fork,clone_ok,&mut output);
            for b in &output { print!("{b:02x}"); }
            print!(" ");
        }
        println!();
    }
}
