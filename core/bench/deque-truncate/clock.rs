use std::collections::VecDeque;

fn fill<T>(q: &mut VecDeque<T>, count: usize, base: usize, front: usize, make: &impl Fn(u64)->T) {
    for i in 0..count {
        let value = ((base+i) as u64).wrapping_mul(2654435761).wrapping_add(97);
        if i < front { q.push_front(make(value)); } else { q.push_back(make(value)); }
    }
}

fn run<T>(n: usize, mode: u64, make: impl Fn(u64)->T, tag: impl Fn(&T)->u64) -> u64 {
    let front = if mode == 0 || mode == 2 { 0 } else { n/4 };
    let mut q = VecDeque::with_capacity(n);
    fill(&mut q, n, 0, front, &make);
    let mut extra = 0;
    match mode {
        2|3 => q.truncate(n/2),
        4 => q.clear(),
        5 => { q.truncate(n/2); extra = n - n/2; }
        6 => { q.clear(); extra = n; }
        7 => q.truncate(n),
        _ => {}
    }
    let mut h = 7*33 + q.len() as u64;
    fill(&mut q, extra, n, 0, &make);
    while let Some(item) = q.pop_front() { h = h.wrapping_mul(33).wrapping_add(tag(&item)); }
    h
}

#[no_mangle]
pub extern "C" fn run_suffix_word(n: u64, mode: u64, result: &mut u64) -> bool {
    *result = run(n as usize, mode, |x| x, |x| *x);
    true
}

#[no_mangle]
pub extern "C" fn run_suffix_owner(n: u64, mode: u64, result: &mut u64) -> bool {
    *result = run(n as usize, mode, |x| Box::<[u64]>::from([x,x^90]), |x| x[0]);
    true
}
