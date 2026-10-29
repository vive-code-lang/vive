use std::io::{self, BufRead};
use std::panic::{catch_unwind, AssertUnwindSafe};

fn observe<T: Copy>(row: &[u64], from: impl Fn(u64) -> T, bits: impl Fn(T) -> u64) {
    let [n, _, m, lo, count, first, stop] = row[..7] else { unreachable!() };
    let mut dst: Vec<T> = row[7..7+n as usize].iter().copied().map(&from).collect();
    let src: Vec<T> = row[7+n as usize..].iter().copied().map(from).collect();
    let flag = if lo > m || count > m-lo { 2 } else {
        let view = &src[lo as usize..(lo+count) as usize];
        u64::from(catch_unwind(AssertUnwindSafe(|| {
            dst[first as usize..stop as usize].copy_from_slice(view);
        })).is_ok())
    };
    print!("{}", (n<<2)|flag);
    for item in dst.into_iter().chain(src) { print!(" {}", bits(item)); }
    println!();
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let kind=std::env::args().nth(1).unwrap();
    for line in io::stdin().lock().lines() {
        let row: Vec<u64>=line.unwrap().split_whitespace().map(|v| v.parse().unwrap()).collect();
        match kind.as_str() {
            "word" => observe(&row, |x| x, |x| x),
            "f32" => observe(&row, |x| f32::from_bits(x as u32), |x| u64::from(x.to_bits())),
            "f64" => observe(&row, f64::from_bits, f64::to_bits),
            _ => unreachable!(),
        }
    }
}
