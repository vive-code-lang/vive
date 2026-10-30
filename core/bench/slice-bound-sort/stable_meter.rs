#![allow(dead_code, non_snake_case)]
mod api { include!(env!("VIVE_HOST_OWNED_API")); }
mod order_inputs;
use api::{Call, Words};
use order_inputs::value;
use std::hint::black_box;

unsafe extern "C" { fn select_start(); fn select_stop(); }

fn accepted<O, E, I>(call: Call<O, E, I>) -> O {
    match call { Call::Success(value) => value, _ => panic!("unexpected refusal") }
}

fn main() {
    let mut args = std::env::args().skip(1);
    let arm = args.next().unwrap();
    let [n, cut, shape, reverse] = std::array::from_fn(|_| args.next().unwrap().parse::<usize>().unwrap());
    let cached = args.next().as_deref() == Some("cached");
    let input: Vec<_> = (0..n).map(|i| (value(i, n, shape as u64) << 32) | i as u64).collect();
    let cmp = |a: &u64, b: &u64| {
        let order = (a >> 32).cmp(&(b >> 32));
        if reverse == 0 { order } else { order.reverse() }
    };
    let actual = if arm == "rust" {
        let mut all = input.clone();
        let child = black_box(&mut all[cut..]);
        unsafe { select_start(); }
        if cached {
            child.sort_by_cached_key(|word| if reverse == 0 { word >> 32 } else { !(word >> 32) });
        } else {
            child.sort_by(cmp);
        }
        black_box(child);
        unsafe { select_stop(); }
        all
    } else {
        let (_, mut words) = accepted(Words::create(n as u64));
        for &item in &input { accepted(words.push(item)); }
        let words = black_box(&mut words);
        unsafe { select_start(); }
        let outcome = if cached { words.cached_child(cut as u64, 1, reverse as u64) }
                      else { words.stable_child(cut as u64, 1, reverse as u64) };
        black_box(accepted(outcome));
        unsafe { select_stop(); }
        let mut all: Vec<_> = (0..n).map(|_| accepted(words.pop()).0).collect();
        all.reverse();
        all
    };
    let mut expected = input;
    expected[cut..].sort_by(cmp);
    assert_eq!(actual, expected);
    let digest = actual.into_iter().fold(7u64, |h,v| h.wrapping_mul(33).wrapping_add(v));
    println!("{digest}");
}
