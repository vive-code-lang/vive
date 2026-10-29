#![allow(dead_code, non_snake_case)]
mod api { include!(env!("VIVE_HOST_OWNED_API")); }
use api::{Call, Words};
use std::hint::black_box;

unsafe extern "C" { fn select_start(); fn select_stop(); }

fn accepted<O, E, I>(call: Call<O, E, I>) -> O {
    match call { Call::Success(value) => value, _ => panic!("unexpected refusal") }
}
fn value(i: usize, n: usize, shape: u64) -> u64 {
    match shape {
        0 => i as u64,
        1 => (n-i) as u64,
        2 => ((i*11939+17)%97) as u64,
        3 => {
            let x = i as u64;
            let x = (x ^ (x >> 30)).wrapping_mul(13_787_848_793_156_543_929);
            let x = (x ^ (x >> 27)).wrapping_mul(10_723_151_780_598_845_931);
            x ^ (x >> 31)
        }
        4 => i.min(n-i) as u64,
        5 => 17,
        _ => unreachable!(),
    }
}

fn main() {
    let mut args = std::env::args().skip(1);
    let arm = args.next().unwrap();
    let fields: Vec<usize> = args.map(|s| s.parse().unwrap()).collect();
    let [n, cut, shape, rank] = fields[..] else { panic!("expected n, cut, shape, rank") };
    let input: Vec<_> = (0..n).map(|i| value(i, n, shape as u64)).collect();
    let mut actual = if arm == "rust" {
        let mut all = input.clone();
        let child = black_box(&mut all[cut..]);
        unsafe { select_start(); }
        let (_, pivot, _) = child.select_nth_unstable_by(black_box(rank), |a,b| a.cmp(b));
        black_box(*pivot);
        unsafe { select_stop(); }
        all
    } else {
        let (_, mut words) = accepted(Words::create(n as u64));
        for &item in &input { accepted(words.push(item)); }
        let words = black_box(&mut words);
        unsafe { select_start(); }
        let outcome = words.select_child(cut as u64, 1, 0, black_box(rank as u64));
        black_box(accepted(outcome));
        unsafe { select_stop(); }
        let mut all: Vec<_> = (0..n).map(|_| accepted(words.pop()).0).collect();
        all.reverse();
        all
    };
    assert_eq!(&actual[..cut], &input[..cut]);
    let pivot = actual[cut+rank];
    assert!(actual[cut..cut+rank].iter().all(|&x| x <= pivot));
    assert!(actual[cut+rank+1..].iter().all(|&x| x >= pivot));
    let mut stock = input[cut..].to_vec();
    stock.sort_unstable();
    actual[cut..].sort_unstable();
    assert_eq!(&actual[cut..], stock);
    println!("{pivot}");
}
