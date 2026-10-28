use std::collections::VecDeque;

fn run<T>(n: usize, mode: u64, make: impl Fn(u64) -> T, read: impl Fn(&T) -> u64) -> u64 {
    let mut q = VecDeque::with_capacity(n);
    for i in 0..n {
        let item = make(i as u64 + 1);
        if i < n / 4 { q.push_front(item); } else { q.push_back(item); }
    }
    let insert = mode & 8 != 0;
    let mode = mode & 7;
    if mode != 0 {
        for i in 0..n.min(64) {
            let last = n - 1;
            let side = match mode { 2 => 0, 3 => 1, _ => i & 1 };
            let near = (i & 7).min(last);
            let index = match mode {
                1 => if side == 0 { 0 } else { last },
                2 => near,
                3 => last - near,
                4 => n / 2,
                5 => (4099 * i + 17) & last,
                _ => unreachable!(),
            };
            if insert {
                let item = if side == 0 { q.pop_front() } else { q.pop_back() }.unwrap();
                q.insert(index, item);
            } else {
                let item = q.remove(index).unwrap();
                if side == 0 { q.push_back(item); } else { q.push_front(item); }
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
pub extern "C" fn run_shift_word(n: u64, mode: u64, out: &mut u64) -> bool {
    *out = run(n as usize, mode, |v| v, |v| *v);
    true
}

#[no_mangle]
pub extern "C" fn run_shift_owner(n: u64, mode: u64, out: &mut u64) -> bool {
    *out = run(n as usize, mode, |v| Box::<[u64]>::from([v, v ^ 90]), |v| v[0]);
    true
}
