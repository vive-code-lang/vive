#![forbid(unsafe_code)]
use std::io::{self, BufRead};
use std::panic::{catch_unwind, AssertUnwindSafe};

fn inspect<T: Copy>(mut values: Vec<T>, first: usize, stop: usize, dest: usize,
                    index: usize, bits: impl Fn(T) -> u64) -> u64 {
    let ok = catch_unwind(AssertUnwindSafe(|| values.copy_within(first..stop, dest))).is_ok();
    if index == values.len() { u64::from(ok) } else { bits(values[index]) }
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let row: Vec<u64> = line.unwrap().split_whitespace().map(|v| v.parse().unwrap()).collect();
        let [width,n,first,stop,dest,index,a,b,c,d] = row[..] else { unreachable!() };
        let data = [a,b,c,d].into_iter().cycle().take(n as usize);
        let args = (first as usize, stop as usize, dest as usize, index as usize);
        let result = if width == 32 {
            inspect(data.map(|x| f32::from_bits(x as u32)).collect(), args.0, args.1, args.2, args.3,
                    |v| u64::from(v.to_bits()))
        } else {
            inspect(data.map(f64::from_bits).collect(), args.0,args.1,args.2,args.3, f64::to_bits)
        };
        println!("{result}");
    }
}
