use std::ops::Range;

fn bounds(n: usize, mode: u64) -> Range<usize> {
    match mode {
        1 => 0..n,
        2 => n / 2..n,
        3 | 6 | 9 | 10 | 11 => n / 4..n - n / 4,
        8 => 0..n / 2,
        4 => n / 2..(n / 2 + 1).min(n),
        5 => 0..n / 4,
        _ => n / 2..n / 2,
    }
}

fn lifecycle<T>(n: usize, mode: u64, make: impl Fn(u64) -> T, tag: impl Fn(&T) -> u64) -> u64 {
    let mut vec = Vec::with_capacity(n);
    for i in 0..n as u64 { vec.push(make(i.wrapping_mul(2654435761).wrapping_add(97))); }
    let mut h = 7u64;
    let mut mix = |x| h = h.wrapping_mul(33).wrapping_add(x);
    mix(vec.len() as u64);
    if let Some(last) = vec.pop() { mix(tag(&last)); vec.push(last); }
    if mode != 0 {
        let mut drain = vec.drain(bounds(n, mode));
        for step in 0.. {
            mix(drain.len() as u64);
            if drain.len() == 0 || matches!(mode, 5 | 11) || (matches!(mode, 6 | 10) && step == 1) { break; }
            let back = mode == 6 || (!matches!(mode, 1 | 9 | 10) && step % 2 == 1);
            let item = if back { drain.next_back() } else { drain.next() }.unwrap();
            mix(tag(&item));
        }
    }
    mix(vec.len() as u64);
    while let Some(item) = vec.pop() { mix(tag(&item)); }
    h
}

#[no_mangle]
pub extern "C" fn run_drain_word(n: u64, mode: u64, result: &mut u64) -> bool {
    *result = lifecycle(n as usize, mode, |x| x, |x| *x);
    true
}

#[no_mangle]
pub extern "C" fn run_drain_owner(n: u64, mode: u64, result: &mut u64) -> bool {
    *result = lifecycle(n as usize, mode, |x| Box::new([x, x ^ 90]), |x| x[0]);
    true
}
