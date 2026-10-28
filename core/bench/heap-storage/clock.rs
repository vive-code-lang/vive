use std::collections::BinaryHeap;

fn run<T: Ord>(n: usize, mode: u64, make: impl Fn(u64) -> T, tag: impl Fn(&T) -> u64) -> u64 {
    let initial = match mode { 4|5 => n/2, 7 => 0, _ => n };
    let capacity = if matches!(mode, 4|5) { initial } else { n };
    let mut heap = BinaryHeap::with_capacity(capacity);
    let value = |i: usize| (i as u64).wrapping_mul(2654435761).wrapping_add(97);
    for i in 0..initial { heap.push(make(value(i))); }
    let mut h = 7u64;
    if matches!(mode, 1|7) {
        let sum = heap.as_slice().iter().fold(0u64, |s,x| s.wrapping_add(tag(x)));
        h = h.wrapping_mul(33).wrapping_add(sum);
    }
    let extra = match mode {
        2 => { heap.clear(); 0 }
        3 => { heap.clear(); n }
        4 => { heap.reserve(n-initial); n-initial }
        5 => { heap.reserve_exact(n-initial); n-initial }
        6 => { heap.reserve(0); 0 }
        7 => n,
        _ => 0,
    };
    h = h.wrapping_mul(33).wrapping_add(heap.len() as u64);
    for i in initial..initial+extra { heap.push(make(value(i))); }
    while let Some(x) = heap.pop() { h = h.wrapping_mul(33).wrapping_add(tag(&x)); }
    h
}

#[no_mangle]
pub extern "C" fn run_heap_word(n:u64, mode:u64, result:&mut u64) -> bool {
    *result=run(n as usize,mode,|x|x,|x|*x); true
}

#[no_mangle]
pub extern "C" fn run_heap_owner(n:u64, mode:u64, result:&mut u64) -> bool {
    *result=run(n as usize,mode,|x|Box::<[u64]>::from([x,x^90]),|x|x[0]); true
}
