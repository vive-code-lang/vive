use std::collections::BinaryHeap;
use std::mem::MaybeUninit;

fn run<T: Ord>(n: u64, mode: u64, make: impl Fn(u64) -> T, tag: impl Fn(&T) -> u64) -> u64 {
    let values: Vec<T> = (0..n).map(|i| make(i.wrapping_mul(2_654_435_761).wrapping_add(97))).collect();
    let mut heap = BinaryHeap::from(values);
    if mode != 0 {
        heap.retain(|item| {
            let value = tag(item);
            match mode {
                1 => true, 2 => false, 3 => value & 1 == 0,
                4 => value & 63 != 0, 5 => value & 63 == 0, _ => unreachable!(),
            }
        });
    }
    (heap.len() as u64).wrapping_mul(33).wrapping_add(heap.peek().map(tag).unwrap_or(0))
}

#[no_mangle]
pub extern "C" fn run_retain_word(n: u64, mode: u64, result: &mut MaybeUninit<u64>) -> bool {
    result.write(run(n, mode, |v| v, |v| *v));
    true
}

#[no_mangle]
pub extern "C" fn run_retain_owner(n: u64, mode: u64, result: &mut MaybeUninit<u64>) -> bool {
    result.write(run(n, mode, |v| -> Box<[u64]> { Box::from([v, v ^ 90]) }, |v| v[0]));
    true
}
