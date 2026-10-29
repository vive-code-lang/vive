use std::io::{self, BufRead};
use std::panic::{catch_unwind, AssertUnwindSafe};

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let args: Vec<u64> = line.unwrap().split_whitespace().map(|x| x.parse().unwrap()).collect();
        let [n, cap, first, stop, salt] = args[..] else { panic!() };
        let mut vec = Vec::with_capacity(cap as usize);
        vec.extend((0..n).map(|i| i ^ salt));
        let ok = catch_unwind(AssertUnwindSafe(|| vec.extend_from_within(first as usize..stop as usize))).is_ok();
        let result = (vec.len() as u64) << 32 | if ok { 1 } else { 3 };
        print!("{result}");
        for item in vec { print!(" {item}"); }
        println!();
    }
}
