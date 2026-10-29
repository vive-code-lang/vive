use std::{cell::RefCell, io::{self, BufRead}, panic::{catch_unwind, AssertUnwindSafe}};

#[derive(Default)]
struct Events { calls: u64, stop: u64, reads: Vec<usize>, drops: Vec<u64> }
thread_local! { static EVENTS: RefCell<Events> = RefCell::default(); }
struct Item(Box<[u64]>);
impl Item {
    fn new(tag: u64) -> Self { Self(vec![tag,tag^90].into_boxed_slice()) }
}
impl Clone for Item {
    fn clone(&self) -> Self {
        let call = EVENTS.with_borrow_mut(|s| {
            s.calls += 1;
            s.reads.push(self.0.as_ptr() as usize);
            if s.calls == s.stop { panic!("clone interrupted"); }
            s.calls
        });
        Self::new(50000 + (call << 7) + self.0[0])
    }
}
impl Drop for Item {
    fn drop(&mut self) {
        assert_eq!(self.0[0]^90,self.0[1]);
        EVENTS.with_borrow_mut(|s|s.drops.push(self.0[0]));
    }
}
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let args: Vec<u64> = line.unwrap().split_whitespace().map(|x|x.parse().unwrap()).collect();
        let [n,cap,first,stop,interrupt] = args[..] else { panic!() };
        EVENTS.with_borrow_mut(|s| *s=Events{stop:interrupt,..Default::default()});
        let mut vec = Vec::with_capacity(cap as usize);
        vec.extend((0..n).map(Item::new));
        let original: Vec<_> = vec.iter().map(|v|v.0.as_ptr() as usize).collect();
        let ok = catch_unwind(AssertUnwindSafe(||vec.extend_from_within(first as usize..stop as usize))).is_ok();
        let calls = EVENTS.with_borrow(|s|s.calls);
        for (i,v) in vec.iter().take(n as usize).enumerate() { assert_eq!(v.0.as_ptr() as usize,original[i]); }
        EVENTS.with_borrow(|s| {
            for (i,&ptr) in s.reads.iter().enumerate() { assert_eq!(ptr,original[first as usize+i]); }
        });
        let phase = if ok {1} else if calls!=0 {2} else {3};
        print!("{}",((vec.len() as u64)<<32) | calls<<3 | phase);
        for v in &vec {print!(" {}",v.0[0]);}
        while let Some(v)=vec.pop() {drop(v);}
        print!(" |");
        EVENTS.with_borrow(|s|for id in &s.drops {print!(" {id}");});
        println!();
    }
}
