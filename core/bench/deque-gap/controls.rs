use std::collections::VecDeque;

fn run<T>(n: u64, mode: u64, out: &mut u64, make: impl Fn(u64) -> T,
          read: impl Fn(u64, &T) -> u64, mark: impl Fn(u64)) -> bool {
    mark(0);
    let mut queue = VecDeque::with_capacity(n as usize);
    for i in 0..n { queue.push_back(make(i)); }
    mark(1);
    for _ in 0..(n / 4 * mode) {
        let item = queue.pop_front().unwrap();
        queue.push_back(item);
    }
    mark(2);
    queue.push_back(make(n));
    mark(3);
    let mut h = 0;
    for i in 0..=n {
        let item = if i & 1 == 0 { queue.pop_front() } else { queue.pop_back() };
        h = read(h, &item.unwrap());
    }
    *out = h;
    drop(queue);
    mark(4);
    true
}

fn wrap_words(n: u64, mode: u64, out: &mut u64, mark: impl Fn(u64)) -> bool {
    run(n, mode, out, |x| x, |h, x| h.wrapping_mul(33).wrapping_add(*x), mark)
}

#[no_mangle]
pub extern "C" fn run_wrap_words(n: u64, mode: u64, out: &mut u64) -> bool {
    wrap_words(n, mode, out, |_| {})
}

#[no_mangle]
pub extern "C" fn run_wrap_owners(n: u64, mode: u64, out: &mut u64) -> bool {
    run(n, mode, out, |x| Box::<[u64]>::from([x, x ^ 90]), |h, item|
        h.wrapping_mul(33).wrapping_add(item[0]).wrapping_mul(33).wrapping_add(item[1]), |_| {})
}
