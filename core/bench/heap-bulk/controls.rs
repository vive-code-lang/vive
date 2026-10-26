use std::collections::BinaryHeap;

fn rank(n: u64, i: u64, mode: u64) -> u64 {
    match mode {
        0 => i.wrapping_mul(2654435761).wrapping_add(109) & (n - 1),
        1 => i,
        2 => n - 1 - i,
        _ => (i.wrapping_mul(2654435761) >> 8) & 31,
    }
}
fn fold(h: u64, x: u64) -> u64 { h.wrapping_mul(33).wrapping_add(x) }

fn run<T: Ord>(n: u64, mode: u64, sorted: bool, key: impl Fn(u64) -> T,
               observe: impl Fn(u64, T) -> u64, out: &mut u64) -> bool {
    let values: Vec<_> = (0..n).map(|i| key(rank(n, i, mode))).collect();
    let mut heap = BinaryHeap::from(values);
    let mut h = 0;
    if sorted {
        let mut values = heap.into_sorted_vec();
        while let Some(value) = values.pop() { h = observe(h, value); }
    } else {
        for _ in 0..16 {
            let Some(value) = heap.pop() else { break; };
            h = observe(h, value);
        }
    }
    *out = h;
    true
}
fn owner(x: u64) -> Box<[u64]> { Box::new([x, x ^ 90]) }
fn read_owner(h: u64, x: Box<[u64]>) -> u64 { fold(fold(h, x[0]), x[1]) }

#[no_mangle]
pub extern "C" fn run_heap_build_words(n: u64, mode: u64, out: &mut u64) -> bool {
    run(n, mode, false, |r| r, fold, out)
}
#[no_mangle]
pub extern "C" fn run_heap_sorted_words(n: u64, mode: u64, out: &mut u64) -> bool {
    run(n, mode, true, |r| r, fold, out)
}
#[no_mangle]
pub extern "C" fn run_heap_build_owners(n: u64, mode: u64, out: &mut u64) -> bool {
    run(n, mode, false, owner, read_owner, out)
}
#[no_mangle]
pub extern "C" fn run_heap_sorted_owners(n: u64, mode: u64, out: &mut u64) -> bool {
    run(n, mode, true, owner, read_owner, out)
}
