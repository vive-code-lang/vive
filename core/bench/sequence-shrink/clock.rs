use std::collections::{BinaryHeap, VecDeque};

trait Payload: Ord {
    fn new(tag: u64) -> Self;
    fn tag(&self) -> u64;
}
impl Payload for u64 {
    fn new(tag: u64) -> Self { tag }
    fn tag(&self) -> u64 { *self }
}
impl Payload for Box<[u64]> {
    fn new(tag: u64) -> Self { Box::from([tag, tag ^ 90]) }
    fn tag(&self) -> u64 { self[0] }
}

macro_rules! lifetime {
    ($name:ident, $collection:ident, $push:expr, $pop:ident) => {
        fn $name<T: Payload>(n: usize, mode: u64) -> u64 {
            let len = match mode { 2 => n / 16, 4 => 0, _ => n / 2 };
            let mut q = $collection::<T>::with_capacity(n);
            for i in 0..len { ($push)(&mut q, T::new(i as u64), i < len / 2); }
            let before = q.capacity();
            let floor = match mode { 0 => n, 3 => n - n / 4, _ => 0 };
            if mode == 0 || mode == 3 { q.shrink_to(floor); } else { q.shrink_to_fit(); }
            let after = q.capacity();
            let valid = if floor > before { after == before } else { after >= len.max(floor) };
            let mut h: u64 = (7 * 33 + 1) * 33 + u64::from(valid);
            while let Some(x) = q.$pop() { h = h.wrapping_mul(33).wrapping_add(x.tag()); }
            h
        }
    };
}
lifetime!(vector, Vec, |q: &mut Vec<T>, x, _| q.push(x), pop);
lifetime!(heap, BinaryHeap, |q: &mut BinaryHeap<T>, x, _| q.push(x), pop);
lifetime!(deque, VecDeque, |q: &mut VecDeque<T>, x, front| {
    if front { q.push_front(x); } else { q.push_back(x); }
}, pop_front);

macro_rules! export {
    ($name:ident, $collection:ident, $payload:ty) => {
        #[no_mangle]
        pub extern "C" fn $name(n: u64, mode: u64, out: &mut u64) -> bool {
            *out = $collection::<$payload>(n as usize, mode);
            true
        }
    };
}
export!(run_seq_vector_word, vector, u64);
export!(run_seq_vector_owner, vector, Box<[u64]>);
export!(run_seq_heap_word, heap, u64);
export!(run_seq_heap_owner, heap, Box<[u64]>);
export!(run_seq_deque_word, deque, u64);
export!(run_seq_deque_owner, deque, Box<[u64]>);
