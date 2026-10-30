use std::{env, hint::black_box};

unsafe extern "C" {
    fn splice_mark(active: u64) -> bool;
    fn vive_splice_words(n: u64, lo: u64, hi: u64, added: u64, result: *mut u64) -> bool;
}

fn fold(h: u64, x: u64) -> u64 {
    h.wrapping_mul(33).wrapping_add(x)
}

fn stock(n: u64, lo: usize, hi: usize, added: u64) -> u64 {
    let mut original: Vec<_> = (1..=n).collect();
    let donor: Vec<_> = (0..added).map(|i| 4*n+i).collect();
    let vec = black_box(&mut original);
    let mut h = 7;
    unsafe { splice_mark(1); }
    for removed in vec.splice(lo..hi, donor) { h = fold(h, removed); }
    black_box((&vec, h));
    unsafe { splice_mark(0); }
    original.into_iter().rev().fold(h, fold)
}

fn main() {
    let mut args = env::args().skip(1);
    let arm = args.next().unwrap();
    let [n, lo, hi, added] = std::array::from_fn(|_| args.next().unwrap().parse::<u64>().unwrap());
    let hash = if arm == "rust" { stock(n, lo as usize, hi as usize, added) } else {
        let mut result = 0;
        assert!(unsafe { vive_splice_words(n, lo, hi, added, &mut result) });
        result
    };
    println!("{hash}");
}
