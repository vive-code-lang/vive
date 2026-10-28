use std::collections::VecDeque;

fn run<T: Ord>(
    n: usize, mode: u64, make: impl Fn(u64) -> T, rank: impl Fn(&T) -> u64,
) -> u64 {
    let pivot = if mode & 1 != 0 { n / 4 } else { 0 };
    let qn = if (2..6).contains(&mode) { n } else { 0 };
    let mut ring = VecDeque::with_capacity(n);
    let mut queries = Vec::with_capacity(qn);
    for i in 0..n {
        let id = if i < pivot { pivot - i - 1 } else { i };
        let item = make((2 * (id / 4)) as u64);
        if i < pivot { ring.push_front(item); } else { ring.push_back(item); }
        if i < qn { queries.push(make((2 * (i / 4) + (i & 1)) as u64)); }
    }
    let mut h = 7u64;
    if mode >= 2 {
        for i in 0..n {
            let index = if mode < 4 { i } else { (i.wrapping_mul(2654435761) + 109) & (n - 1) };
            let key = if mode < 6 { &queries[index] } else { &ring[index] };
            let (pos, found) = match i % 3 {
                0 => (ring.partition_point(|x| x < key), false),
                1 => (ring.partition_point(|x| x <= key), false),
                _ => {
                    let at = ring.partition_point(|x| x < key);
                    (at, ring.get(at) == Some(key))
                }
            };
            h = h.wrapping_mul(33).wrapping_add(pos as u64).wrapping_mul(33).wrapping_add(found as u64);
        }
    }
    while let Some(item) = queries.pop() { h = h.wrapping_mul(33).wrapping_add(rank(&item)); }
    while let Some(item) = ring.pop_front() { h = h.wrapping_mul(33).wrapping_add(rank(&item)); }
    h
}

#[no_mangle]
pub extern "C" fn run_search_word(n: u64, mode: u64, result: &mut u64) -> bool {
    *result = run(n as usize, mode, |x| x, |x| *x);
    true
}

#[no_mangle]
pub extern "C" fn run_search_owner(n: u64, mode: u64, result: &mut u64) -> bool {
    *result = run(n as usize, mode, |x| Box::<[u64]>::from([x, x ^ 90]), |x| x[0]);
    true
}
