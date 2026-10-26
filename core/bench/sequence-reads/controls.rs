use std::collections::{LinkedList,VecDeque};

type Pair = Box<[u64]>;

fn pair(x: u64) -> Pair { Box::new([x, x ^ 90]) }
fn read(h: u64, x: &[u64]) -> u64 {
    h.wrapping_mul(33).wrapping_add(x[0]).wrapping_mul(33).wrapping_add(x[1])
}

#[no_mangle]
pub extern "C" fn run_deque_reads(n: u64, mode: u64, out: &mut u64) -> bool {
    let mut q = VecDeque::with_capacity(n as usize);
    for i in 0..n { q.push_back(pair(i)); }
    for _ in 0..n/4 {
        let x = q.pop_front().unwrap();
        q.push_back(x);
    }
    let mut h = q.len() as u64;
    if let Some(first) = q.front() {
        let last = q.back().unwrap();
        h = read(read(h,first),last);
        for i in 0..n {
            let index = if mode == 0 { i } else { (i.wrapping_mul(2654435761)+109)&(n-1) };
            h = read(h,q.get(index as usize).unwrap());
        }
    }
    *out=h;
    true
}

#[no_mangle]
pub extern "C" fn run_list_reads(n: u64, mode: u64, out: &mut u64) -> bool {
    let mut list = LinkedList::new();
    for i in 0..n { list.push_back(pair(i)); }
    for _ in 0..n/4 {
        let x = list.pop_front().unwrap();
        list.push_back(x);
    }
    let mut h = list.len() as u64;
    if let Some(first) = list.front() { h = read(read(h,first),list.back().unwrap()); }
    if mode == 0 {
        for x in &list { h=read(h,x); }
    } else {
        for x in list.iter().rev() { h=read(h,x); }
    }
    *out=h;
    true
}
