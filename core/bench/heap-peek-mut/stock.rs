use std::cmp::Ordering;
use std::collections::{BinaryHeap, binary_heap::PeekMut};

struct Job { rank: u64, id: u64, data: Box<[u64; 2]> }
impl PartialEq for Job { fn eq(&self, other: &Self) -> bool { (self.rank, self.id) == (other.rank, other.id) } }
impl Eq for Job {}
impl PartialOrd for Job { fn partial_cmp(&self, other: &Self) -> Option<Ordering> { Some(self.cmp(other)) } }
impl Ord for Job { fn cmp(&self, other: &Self) -> Ordering { (self.rank, self.id).cmp(&(other.rank, other.id)) } }

fn mix(h: &mut u64, v: u64) { *h = h.wrapping_mul(33).wrapping_add(v); }
fn observe(h: &mut u64, job: &Job) {
    for x in [job.rank, job.id, job.data[0], job.data[1]] { mix(h, x); }
}
fn run(n: u64, steps: u64, mode: u64, seed: u64) -> u64 {
    let mut heap = BinaryHeap::with_capacity(n as usize);
    for id in 0..n {
        heap.push(Job { rank: (id.wrapping_mul(13) ^ seed) & 15, id, data: Box::new([id, id ^ 90]) });
    }
    let mut h = 7;
    for i in 0..steps {
        let Some(mut top) = heap.peek_mut() else { mix(&mut h, 225); break; };
        observe(&mut h, &top);
        match mode {
            1 => top.rank = i & 3,
            2 => top.rank = top.rank.wrapping_add(17+i),
            3 if i&1 == 0 => top.rank = i & 3,
            3 | 4 => drop(PeekMut::pop(top)),
            _ => (),
        }
    }
    mix(&mut h, heap.len() as u64);
    while let Some(job) = heap.pop() { observe(&mut h, &job); }
    h
}

#[cfg(not(vive_clock))]
fn main() {
    use std::io::{self, BufRead};
    for line in io::stdin().lock().lines() {
        let v: Vec<u64> = line.unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        println!("{}", run(v[0], v[1], v[2], v[3]));
    }
}

#[cfg(vive_clock)]
#[no_mangle]
pub extern "C" fn run_heap_edit(n: u64, mode: u64, result: &mut u64) -> bool {
    let steps = if mode == 5 { 0 } else { n };
    *result = run(n, steps, mode, 7);
    true
}
