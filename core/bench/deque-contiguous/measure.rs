use std::{collections::VecDeque, env, hint::black_box};

unsafe extern "C" {
    fn rotation_meter(active: u64) -> bool;
    fn vive_contiguous_words(cap: u64, n: u64, front: u64, result: *mut u64) -> bool;
}

fn stock(cap: usize, n: usize, front: usize) -> u64 {
    let mut deque = VecDeque::with_capacity(cap);
    for i in 0..n {
        let v = i as u64 + 1;
        if i < front { deque.push_front(v) } else { deque.push_back(v) }
    }
    let data = black_box(&mut deque);
    unsafe { rotation_meter(1); }
    black_box(data.make_contiguous());
    unsafe { rotation_meter(0); }
    deque.into_iter().fold(7u64, |acc, v| acc.wrapping_mul(33).wrapping_add(v))
}

fn main() {
    let mut args = env::args().skip(1);
    let arm = args.next().unwrap();
    let [cap, n, front] = std::array::from_fn(|_| args.next().unwrap().parse().unwrap());
    let digest = if arm == "rust" {
        stock(cap as usize, n as usize, front as usize)
    } else {
        let mut digest = 0;
        assert!(unsafe { vive_contiguous_words(cap, n, front, &mut digest) });
        digest
    };
    println!("{digest}");
}
