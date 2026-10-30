use std::{collections::VecDeque, env, hint::black_box};

unsafe extern "C" {
    fn deque_mark(active: u64) -> bool;
    fn vive_runs_walk(n: u64, wrapped: u64, stride: u64, reverse: u64, result: *mut u64) -> bool;
}

fn stock(n: usize, wrapped: bool, stride: usize, reverse: bool) -> u64 {
    let mut deque = VecDeque::with_capacity(n);
    for v in 1..=n as u64 {
        if wrapped && v%2 == 0 { deque.push_front(v) } else { deque.push_back(v) }
    }
    let d = black_box(&mut deque);
    unsafe { deque_mark(1); }
    let (first, second) = d.as_mut_slices();
    let runs = if reverse { [second, first] } else { [first, second] };
    for run in runs {
        for i in (0..run.len()).step_by(stride) { run[i] += i as u64 + 1 }
    }
    black_box(&d);
    unsafe { deque_mark(0); }
    deque.into_iter().fold(7u64, |h,v|h.wrapping_mul(33).wrapping_add(v))
}

fn main() {
    let mut args = env::args().skip(1);
    let arm = args.next().unwrap();
    let [n,wrapped,stride,reverse] = std::array::from_fn(|_|args.next().unwrap().parse().unwrap());
    let digest = if arm=="rust" {
        stock(n as usize,wrapped!=0,stride as usize,reverse!=0)
    } else {
        let mut value=0;
        assert!(unsafe { vive_runs_walk(n,wrapped,stride,reverse,&mut value) });
        value
    };
    println!("{digest}");
}
