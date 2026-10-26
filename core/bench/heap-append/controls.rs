use std::collections::BinaryHeap;

fn run<T: Ord>(n: u64, mode: u64, make: impl Fn(u64) -> T,
               fold: impl Fn(u64, T) -> u64, out: &mut u64) -> bool {
    let split = match mode { 0 => n / 2, 1 => n - n / 64, _ => n / 64 };
    let build = |lo, hi, cap| {
        let mut items = Vec::with_capacity(cap as usize);
        for i in lo..hi {
            items.push(make((i * 2654435761 + 109) & n.wrapping_sub(1)));
        }
        BinaryHeap::from(items)
    };
    let mut a = build(0, split, if mode == 3 { n } else { split });
    let mut b = build(split, n, n - split);
    a.append(&mut b);
    let mut h = b.len() as u64;
    for _ in 0..16 {
        let Some(item) = a.pop() else { break };
        h = fold(h, item);
    }
    *out = h;
    true
}
fn fold(h: u64, x: u64) -> u64 { h.wrapping_mul(33).wrapping_add(x) }

#[no_mangle]
pub extern "C" fn run_append_words(n: u64, mode: u64, out: &mut u64) -> bool {
    run(n, mode, |x| x, fold, out)
}
#[no_mangle]
pub extern "C" fn run_append_owners(n: u64, mode: u64, out: &mut u64) -> bool {
    run(n, mode, |x| Box::new([x, x ^ 90]) as Box<[u64]>,
        |h, x| fold(fold(h, x[0]), x[1]), out)
}
