use std::collections::VecDeque;

fn fold(h: u64, x: u64) -> u64 { h.wrapping_mul(33).wrapping_add(x) }

fn run<T>(n: u64, mode: u64, make: impl Fn(u64) -> T, observe: impl Fn(u64, T) -> u64,
          out: &mut u64) -> bool {
    let mut q = VecDeque::with_capacity(n.min(16) as usize);
    let mut h = 0;
    let mut seen = 0;
    for i in 0..n {
        q.push_back(make(i));
        let pushed = i + 1;
        let pops = match mode {
            1 if pushed & 255 == 0 => 256,
            2 if pushed > 1024 => 1,
            3 if pushed == n / 2 => n / 4,
            _ => 0,
        };
        for _ in 0..pops { h = observe(h, q.pop_front().unwrap()); seen += 1; }
    }
    if mode == 3 {
        while let Some(x) = q.pop_front() { drop(x); }
    } else {
        while let Some(x) = q.pop_front() { h = observe(h, x); seen += 1; }
    }
    *out = fold(h, seen);
    true
}

#[no_mangle]
pub extern "C" fn run_fifo_words(n: u64, mode: u64, out: &mut u64) -> bool {
    run(n, mode, |x| x, fold, out)
}
#[no_mangle]
pub extern "C" fn run_fifo_owners(n: u64, mode: u64, out: &mut u64) -> bool {
    run(n, mode, |x| Box::new([x, x ^ 90]) as Box<[u64]>,
        |h,x| fold(fold(h,x[0]),x[1]), out)
}
