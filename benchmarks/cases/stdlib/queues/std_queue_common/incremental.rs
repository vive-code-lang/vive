use std::collections::BinaryHeap;

fn incremental<T: Ord>(n: u64, mode: u64, make: impl Fn(u64) -> T, fold: impl Fn(u64, T) -> u64) -> u64 {
    let mut heap = BinaryHeap::with_capacity(n as usize);
    for i in 0..n {
        let rank = match mode {
            0 => (i * 2654435761 + 109) & (n - 1), 1 => i, 2 => n - 1 - i, _ => ((i * 2654435761) >> 8) & 31,
        };
        heap.push(make(rank));
    }
    let mut h = 0;
    for _ in 0..16 {
        let Some(value) = heap.pop() else { break };
        h = fold(h, value);
    }
    h
}

#[no_mangle]
pub extern "C" fn run_incremental_words(n: u64, mode: u64, out: &mut u64) -> bool {
    *out = incremental(n, mode, |v| v, |h, v| h.wrapping_mul(33).wrapping_add(v));
    true
}
#[no_mangle]
pub extern "C" fn run_incremental_owners(n: u64, mode: u64, out: &mut u64) -> bool {
    *out = incremental(n, mode, |v| Box::<[u64]>::from([v, v ^ 90]),
                       |h, v| h.wrapping_mul(33).wrapping_add(v[0]).wrapping_mul(33).wrapping_add(v[1]));
    true
}
