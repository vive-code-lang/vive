#![forbid(unsafe_code)]
use std::cell::RefCell;
use std::io::{self, BufRead};
use std::panic::{catch_unwind, AssertUnwindSafe};

thread_local! { static DROPS: RefCell<Vec<(usize, u64)>> = const { RefCell::new(Vec::new()) }; }
struct Item { id: usize, payload: Box<[u64; 2]> }
impl Drop for Item {
    fn drop(&mut self) { DROPS.with_borrow_mut(|d| d.push((self.id,self.payload[0]))); }
}
fn fold(h: u64, x: u64) -> u64 { h.wrapping_mul(33).wrapping_add(x) }

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let args: Vec<usize> = line.unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        let [n,shape,method,rule,stop] = args[..] else { unreachable!() };
        let mut vec = Vec::with_capacity(n+2);
        let mut addresses = Vec::new();
        for i in 0..n {
            let tag = match shape { 0 => i, 1 => 0, 2 => i/2&3, _ => i&1 } as u64;
            let x = Item { id: i+1, payload: Box::new([tag,tag^90]) };
            addresses.push(std::ptr::from_ref(x.payload.as_ref()));
            vec.push(x);
        }
        let base = vec.as_ptr();
        let mut visits = Vec::new();
        let mut calls = 0;
        let mut touch = |x: &mut Item| {
            let tag = x.payload[0];
            assert_eq!(addresses[x.id-1],std::ptr::from_ref(x.payload.as_ref()));
            assert_eq!(x.payload[1],tag^90);
            visits.push((x.id,tag));
            let step = visits.len();
            x.payload[0] += 256;
            x.payload[1] = x.payload[0]^90;
            if step == stop { panic!("interrupted after mutation"); }
            match rule { 0 => step as u64, 1 => 0, 3 => (tag^step as u64)&3, _ => tag&3 }
        };
        let result = catch_unwind(AssertUnwindSafe(|| {
            if method == 0 {
                vec.dedup_by(|later,earlier| {
                    calls += 1;
                    let a = touch(later);
                    let b = touch(earlier);
                    a == if rule == 4 { (b + 1) & 3 } else { b }
                });
            } else {
                vec.dedup_by_key(|x| { calls+=1; touch(x) });
            }
        }));
        assert_eq!((vec.as_ptr(),vec.capacity()),(base,n+2));
        let kept: Vec<_> = vec.iter().map(|x| x.id).collect();
        let phase = if result.is_ok() { 1 } else { 2 };
        let mut h = [phase,calls,visits.len() as u64,vec.len() as u64,vec.capacity() as u64].into_iter().fold(7,fold);
        while let Some(x) = vec.pop() {
            assert_eq!(addresses[x.id-1],std::ptr::from_ref(x.payload.as_ref()));
            h=fold(h,x.payload[0]);
        }
        print!("{h}|");
        for (i,(id,tag)) in visits.iter().enumerate() { print!("{}{id},{tag}",if i==0 {""} else {" "}); }
        print!("|");
        for (i,id) in kept.iter().enumerate() { print!("{}{id}",if i==0 {""} else {" "}); }
        print!("|");
        DROPS.with_borrow_mut(|d| { for (i,(id,tag)) in d.drain(..).enumerate() {
            print!("{}{id},{tag}",if i==0 {""} else {" "});
        }});
        println!();
    }
}
