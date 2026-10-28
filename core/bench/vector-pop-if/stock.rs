#![forbid(unsafe_code)]
use std::cell::RefCell;
use std::io::{self, BufRead};
use std::panic::{catch_unwind, AssertUnwindSafe};

thread_local! { static DROPS: RefCell<Vec<(usize, u64)>> = const { RefCell::new(Vec::new()) }; }
struct Item { id: usize, payload: Box<[u64; 2]> }
impl Drop for Item {
    fn drop(&mut self) { DROPS.with_borrow_mut(|d| d.push((self.id, self.payload[0]))); }
}
fn fold(h: u64, v: u64) -> u64 { h.wrapping_mul(33).wrapping_add(v) }

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let args: Vec<usize> = line.unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        let [n, mode, steps, shape] = args[..] else { unreachable!() };
        let mut vec = Vec::with_capacity(n + 2);
        let mut addresses = Vec::new();
        for i in 0..n {
            let tag = (if shape == 0 { i } else { i & 3 }) as u64;
            let item = Item { id: i+1, payload: Box::new([tag, tag ^ 90]) };
            addresses.push(std::ptr::from_ref(item.payload.as_ref()));
            vec.push(item);
        }
        let base = vec.as_ptr();
        let mut visits = Vec::new();
        let mut removed = 7;
        let mut phase = 1;
        for _ in 0..steps {
            let out = catch_unwind(AssertUnwindSafe(|| vec.pop_if(|item| {
                assert_eq!(addresses[item.id-1], std::ptr::from_ref(item.payload.as_ref()));
                visits.push((item.id, item.payload[0]));
                item.payload[0] ^= 256;
                item.payload[1] = item.payload[0] ^ 90;
                match mode { 0 => false, 2 => item.payload[0]&1==0,
                             3 => panic!("predicate interrupted"), _ => true }
            })));
            let Ok(out) = out else { phase = 2; break };
            if let Some(held) = out {
                removed = fold(removed, held.payload[0]);
                if mode == 4 {
                    let tag = held.payload[0] + 1024;
                    let replacement = Item { id: addresses.len()+1, payload: Box::new([tag,tag^90]) };
                    addresses.push(std::ptr::from_ref(replacement.payload.as_ref()));
                    vec.push(replacement);
                }
                assert_eq!(addresses[held.id-1], std::ptr::from_ref(held.payload.as_ref()));
                drop(held);
            }
        }
        assert_eq!((vec.as_ptr(),vec.capacity()), (base,n+2));
        let kept: Vec<_> = vec.iter().map(|x| x.id).collect();
        let mut h = [phase,visits.len() as u64,removed,vec.len() as u64,vec.capacity() as u64]
            .into_iter().fold(7, fold);
        while let Some(x) = vec.pop() {
            assert_eq!(addresses[x.id-1], std::ptr::from_ref(x.payload.as_ref()));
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
