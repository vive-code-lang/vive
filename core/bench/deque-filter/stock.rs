#![forbid(unsafe_code)]
use std::cell::RefCell;
use std::collections::VecDeque;
use std::io::{self, BufRead};

thread_local! { static DROPS: RefCell<Vec<(usize, u64, u64)>> = const { RefCell::new(Vec::new()) }; }
struct Resident { id: usize, generation: u64, payload: Box<[u64; 2]> }
impl Drop for Resident {
    fn drop(&mut self) {
        assert_eq!(self.payload[1], self.payload[0] ^ 90);
        DROPS.with_borrow_mut(|v| v.push((self.id, self.generation, self.payload[0])));
    }
}
fn keep(tag: u64, predicate: usize) -> bool {
    match predicate { 0 => true, 1 => false, 2 => tag & 1 == 0, 3 => tag != 1, _ => unreachable!() }
}
fn fold(h: u64, value: u64) -> u64 { h.wrapping_mul(33).wrapping_add(value) }

fn main() {
    for line in io::stdin().lock().lines() {
        let args: Vec<usize> = line.unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        let [cap,n,front,limit,predicate,mode] = args[..] else { unreachable!() };
        let mut ring = VecDeque::with_capacity(cap);
        let mut addresses = Vec::new();
        for id in 0..n {
            let tag=(id & 3) as u64;
            let item=Resident { id, generation:0, payload:Box::new([tag,tag^90]) };
            addresses.push(std::ptr::from_ref(item.payload.as_ref()));
            if id < front { ring.push_front(item) } else { ring.push_back(item) }
        }
        let capacity=ring.capacity();
        let originals: Vec<_> = ring.iter().map(|x| x.id).collect();
        let mut calls=Vec::new();
        let mut seen=0;
        let mut h=11;
        if mode == 0 {
            ring.retain(|x| {
                calls.push(x.id);
                if seen == limit { return true; }
                seen += 1;
                h=fold(h,x.payload[0]);
                keep(x.payload[0],predicate)
            });
        } else {
            ring.retain_mut(|x| {
                calls.push(x.id);
                if seen == limit { return true; }
                seen += 1;
                h=fold(h,x.payload[0]);
                let tag=x.payload[0]^1;
                if mode == 2 {
                    let next=Resident { id:x.id, generation:1, payload:Box::new([tag,tag^90]) };
                    addresses[x.id]=std::ptr::from_ref(next.payload.as_ref());
                    *x=next;
                } else {
                    *x.payload=[tag,tag^90];
                }
                keep(tag,predicate)
            });
        }
        assert_eq!(calls,originals);
        assert_eq!(capacity,ring.capacity());
        h=fold(fold(h,seen as u64),ring.len() as u64);
        let mut survivors=Vec::new();
        while let Some(item)=ring.pop_front() {
            assert_eq!(std::ptr::from_ref(item.payload.as_ref()),addresses[item.id]);
            h=fold(fold(h,item.id as u64),item.payload[0]);
            survivors.push((item.id,item.generation,item.payload[0]));
        }
        print!("{h}|");
        for (id,g,t) in survivors { print!(" {id},{g},{t}"); }
        print!("|");
        for id in calls.into_iter().take(seen) { print!(" {id}"); }
        print!("|");
        DROPS.with_borrow_mut(|v| for (id,g,t) in v.drain(..) { print!(" {id},{g},{t}"); });
        println!();
    }
}
