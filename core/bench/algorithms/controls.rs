use std::collections::BinaryHeap;

fn fold(state: u64, value: u64) -> u64 {
    state.wrapping_mul(33).wrapping_add(value)
}

#[no_mangle]
pub extern "C" fn run_search(n: u64, shuffled: u64, out: &mut u64) -> bool {
    let data: Vec<_> = (0..n).map(|i| i & !1).collect();
    let mut digest = 0;
    for i in 0..n {
        let key = if shuffled == 0 { i } else {
            i.wrapping_mul(2654435761).wrapping_add(109) & (n - 1)
        };
        let pos = data.partition_point(|x| *x < key);
        let found = data.get(pos) == Some(&key);
        digest = fold(fold(digest, pos as u64), u64::from(found));
    }
    *out = digest;
    true
}

#[derive(Ord, PartialOrd, Eq, PartialEq)]
struct Ticket { rank: u64, payload: Box<[u64]> }

impl Ticket {
    fn new(id: u64) -> Self {
        Self { rank: (id.wrapping_mul(2654435761) >> 8) & 63, payload: Box::new([id, id ^ 90]) }
    }

    fn fold(&self, digest: u64) -> u64 {
        fold(fold(fold(digest, self.rank), self.payload[0]), self.payload[1])
    }
}

#[no_mangle]
pub extern "C" fn run_heap(n: u64, reserved: u64, out: &mut u64) -> bool {
    let mut heap = BinaryHeap::with_capacity(if reserved == 0 { 0 } else { n as usize });
    for i in 0..n { heap.push(Ticket::new(i)); }
    let mut digest = 0;
    for _ in 0..n / 2 { digest = heap.pop().unwrap().fold(digest); }
    for i in n..n + n / 2 { heap.push(Ticket::new(i)); }
    if heap.len() != n as usize { return false; }
    while let Some(item) = heap.pop() { digest = item.fold(digest); }
    *out = digest;
    true
}

#[no_mangle]
pub extern "C" fn run_stable(n: u64, mode: u64, out: &mut u64) -> bool {
    let mut values: Vec<_> = (0..n).map(|i| {
        let mut item = Ticket::new(i);
        item.rank = match mode { 0 => item.rank, 1 => i >> 3, 2 => (n - i - 1) >> 3, _ => 0 };
        item
    }).collect();
    values.sort_by_key(|item| item.rank);
    *out = values.into_iter().rev().fold(1, |d, item| item.fold(d));
    true
}
