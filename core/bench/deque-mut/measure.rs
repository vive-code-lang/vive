use std::{collections::VecDeque, env, hint::black_box};

unsafe extern "C" {
    fn deque_mark(active: u64) -> bool;
    fn vive_deque_walk(n: u64, wrapped: u64, interior: u64, direction: u64, result: *mut u64) -> bool;
}

fn stock(n: usize, wrapped: bool, interior: bool, dir: u64) -> u64 {
    let mut words = VecDeque::with_capacity(n);
    for value in 1..=n as u64 {
        if wrapped && value%2 == 0 { words.push_front(value) } else { words.push_back(value) }
    }
    let deq = black_box(&mut words);
    let first = n/4;
    unsafe { deque_mark(1); }
    let mut iter = if interior { deq.range_mut(first..n-first) } else { deq.iter_mut() };
    let mut i = 0;
    loop {
        let v = if dir == 0 || (dir == 2 && i%2 == 0) { iter.next() } else { iter.next_back() };
        let Some(v) = v else { break };
        i += 1;
        *v += i;
    }
    black_box(&deq);
    unsafe { deque_mark(0); }
    words.into_iter().fold(7u64, |h,v| h.wrapping_mul(33).wrapping_add(v))
}

fn main() {
    let mut args = env::args().skip(1);
    let arm = args.next().unwrap();
    let [n, wrapped, interior, dir] = std::array::from_fn(|_|args.next().unwrap().parse::<u64>().unwrap());
    let result = if arm == "rust" {
        stock(n as usize, wrapped!=0, interior!=0, dir)
    } else {
        let mut result = 0;
        assert!(unsafe { vive_deque_walk(n, wrapped, interior, dir, &mut result) });
        result
    };
    println!("{result}");
}
