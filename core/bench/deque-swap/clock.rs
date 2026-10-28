use std::collections::VecDeque;

fn run<T>(n: usize, mode: u64, make: impl Fn(u64) -> T, read: impl Fn(&T) -> u64) -> u64 {
    let mut q = VecDeque::with_capacity(n);
    for i in 0..n {
        let item = make(i as u64 + 1);
        if i < n / 4 { q.push_front(item); } else { q.push_back(item); }
    }
    if mode != 0 && n > 0 {
        let mask = n - 1;
        for i in 0..n {
            let mut pos = (i * 13 + 7) & mask;
            match mode {
                1 => q.swap(pos, mask - pos),
                2 => q.swap(pos, pos),
                7 => assert!(q.swap_remove_back(n).is_none()),
                _ => {
                    let back = mode == 4 || (mode >= 5 && i & 1 != 0);
                    if mode == 6 { pos = if back { mask } else { 0 }; }
                    if back {
                        let item = q.swap_remove_back(pos).unwrap();
                        q.push_front(item);
                    } else {
                        let item = q.swap_remove_front(pos).unwrap();
                        q.push_back(item);
                    }
                }
            }
        }
    }
    let mut h = 7u64;
    while let Some(item) = q.pop_front() {
        h = h.wrapping_mul(33).wrapping_add(read(&item));
    }
    h
}

#[no_mangle]
pub extern "C" fn run_swap_word(n: u64, mode: u64, out: &mut u64) -> bool {
    *out = run(n as usize, mode, |v| v, |v| *v);
    true
}

#[no_mangle]
pub extern "C" fn run_swap_owner(n: u64, mode: u64, out: &mut u64) -> bool {
    *out = run(n as usize, mode, |v| Box::<[u64]>::from([v, v ^ 90]), |v| v[0]);
    true
}
