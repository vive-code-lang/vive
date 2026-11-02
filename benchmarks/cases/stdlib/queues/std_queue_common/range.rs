include!("src/stock.rs");
include!("region.rs");

fn varied_pivot(q: &VecDeque<Element>, op: u64, pivot: usize) -> u64 {
    let n = q.len();
    let a = n / 4;
    let (start, stop) = match op {
        0 | 2 => (a, a + 1),
        1 => (a, a),
        3 => { let s = a.saturating_sub(4); (s, n.min(s + 8)) },
        7 => (0, n),
        _ => (n / 8, n - n / 8),
    };
    let mut iter = q.range(start..stop);
    let mut back = op == 5;
    let mut h = 7;
    loop {
        let item = if back { iter.next_back() } else { iter.next() };
        let Some(item) = item else { return h };
        h = digest(h, item, &q[pivot]);
        back ^= op == 6;
    }
}

#[no_mangle]
pub extern "C" fn run_ranges(n: u64, mode: u64, rounds: u64, out: &mut u64) -> bool {
    let fixture = unsafe { Box::from_raw(state_make(n, mode)) };
    let mut h = 0u64;
    unsafe { queue_mark(1); }
    for i in 0..rounds {
        h = h.wrapping_mul(33).wrapping_add(varied_pivot(&fixture.0, mode >> 1, ((i * 37 + 19) & (n - 1)) as usize));
    }
    unsafe { queue_mark(0); }
    *out = h;
    true
}
