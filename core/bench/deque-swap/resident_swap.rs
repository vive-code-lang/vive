#![forbid(unsafe_code)]
use std::cell::RefCell;
use std::collections::VecDeque;
use std::io::{self,BufRead};
use std::panic::{catch_unwind,AssertUnwindSafe};

thread_local! { static DROPS:RefCell<Vec<(usize,u64)>>=const { RefCell::new(Vec::new()) }; }
struct Resident { id:usize, words:Box<[u64;2]> }
impl Drop for Resident {
    fn drop(&mut self) { DROPS.with_borrow_mut(|v| v.push((self.id,self.words[0]))); }
}
fn fold(h:u64,x:u64)->u64 { h.wrapping_mul(33).wrapping_add(x) }

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let args:Vec<usize>=line.unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        let [cap,n,front,left,right]=args[..] else { unreachable!() };
        let mut q=VecDeque::with_capacity(cap);
        let mut originals=Vec::new();
        for i in 0..n {
            let tag=(i&3) as u64;
            let x=Resident{id:i,words:Box::new([tag,tag^90])};
            originals.push(std::ptr::from_ref(x.words.as_ref()));
            if i<front { q.push_front(x); } else { q.push_back(x); }
        }
        let places:Vec<_>=q.iter().map(std::ptr::from_ref).collect();
        let ok=catch_unwind(AssertUnwindSafe(|| q.swap(left,right))).is_ok();
        assert_eq!((q.capacity(),q.len()),(cap,n));
        assert!(q.iter().map(std::ptr::from_ref).eq(places));
        let mut h=fold(fold(if ok {11} else {13},cap as u64),n as u64);
        while let Some(x)=q.pop_front() {
            assert_eq!(std::ptr::from_ref(x.words.as_ref()),originals[x.id]);
            assert_eq!(x.words[1],x.words[0]^90);
            h=fold(fold(h,x.id as u64),x.words[0]);
        }
        print!("{h} {ok}");
        DROPS.with_borrow_mut(|v| for (id,tag) in v.drain(..) { print!(" {id},{tag}"); });
        println!();
    }
}
