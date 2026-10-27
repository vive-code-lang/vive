fn lifecycle<T>(n: usize, mode: u64, make: impl Fn(u64) -> T, tag: impl Fn(&T) -> u64) -> u64 {
    let (rounds, boundary, refill) = match mode {
        0 => (0, 0, n),
        1 => (1, 0, 0),
        2 => (1, n / 2, n),
        3 => (4, 0, n),
        4 => (4, n.saturating_sub(1), n),
        _ => (4, usize::MAX, n),
    };
    let mut vec = Vec::with_capacity(n);
    let mut h = 7u64;
    let mut mix = |x| h = h.wrapping_mul(33).wrapping_add(x);
    for epoch in 0..=rounds {
        let target = if epoch == 0 { n } else { refill };
        for i in vec.len()..target {
            let id = (epoch * 65537 + i) as u64;
            vec.push(make(id.wrapping_mul(2654435761).wrapping_add(97)));
        }
        mix(vec.len() as u64);
        if let Some(last) = vec.pop() {
            mix(tag(&last));
            vec.push(last);
        }
        if epoch < rounds {
            if matches!(mode, 1 | 3) { vec.clear(); } else { vec.truncate(boundary); }
            mix(vec.len() as u64);
        }
    }
    while let Some(item) = vec.pop() { mix(tag(&item)); }
    h
}

#[no_mangle]
pub extern "C" fn run_cut_word(n: u64, mode: u64, result: &mut u64) -> bool {
    *result = lifecycle(n as usize, mode, |x| x, |x| *x);
    true
}

#[no_mangle]
pub extern "C" fn run_cut_owner(n: u64, mode: u64, result: &mut u64) -> bool {
    *result = lifecycle(n as usize, mode, |x| Box::new([x, x ^ 90]), |x| x[0]);
    true
}
