use std::collections::VecDeque;

fn rotate<T>(n: u64, mode: u64, out: &mut u64, make: impl Fn(u64) -> T,
             fold: impl Fn(u64, T) -> u64) -> bool {
    let mut q = VecDeque::with_capacity((if mode < 2 { n } else { 2 * n }) as usize);
    for i in 0..n {
        if i < n / 2 { q.push_front(make(i)); } else { q.push_back(make(i)); }
    }
    let count = (n / 4) as usize;
    if mode & 1 == 0 { q.rotate_left(count); } else { q.rotate_right(count); }
    let mut h = 0;
    while let Some(item) = q.pop_front() { h = fold(h, item); }
    *out = h;
    true
}

#[no_mangle]
pub extern "C" fn run_rotate_words(n: u64, mode: u64, out: &mut u64) -> bool {
    rotate(n, mode, out, |x| x, |h, x| h.wrapping_mul(33).wrapping_add(x))
}

#[no_mangle]
pub extern "C" fn run_rotate_owners(n: u64, mode: u64, out: &mut u64) -> bool {
    rotate(n, mode, out, |x| Box::<[u64]>::from([x, x ^ 90]), |h, x|
        h.wrapping_mul(33).wrapping_add(x[0]).wrapping_mul(33).wrapping_add(x[1]))
}
