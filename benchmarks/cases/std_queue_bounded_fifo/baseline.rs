use std::collections::VecDeque;

#[no_mangle]
pub extern "C" fn run_window(n: u64, width: u64, seed: u64, _retry: u64, out: &mut u64) -> bool {
    let mut queue = VecDeque::new();
    for id in 0..n {
        queue.push_back(Box::new([id, id ^ 90]));
        if id >= seed && queue.len() as u64 > width { queue.pop_front(); }
    }
    let mut h = 7 * 33 + queue.len() as u64;
    while let Some(item) = queue.pop_front() {
        h = h.wrapping_mul(33).wrapping_add(item[0]).wrapping_mul(33).wrapping_add(item[1]);
    }
    *out = h; true
}
