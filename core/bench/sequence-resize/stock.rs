use std::{cell::RefCell, io::{self, BufRead}, panic::{catch_unwind, AssertUnwindSafe}};
#[cfg(ring)]
use std::collections::VecDeque;

#[derive(Default)]
struct Events { calls: u64, stop: u64, drops: Vec<u64> }
thread_local! { static EVENTS: RefCell<Events> = RefCell::default(); }
struct Item(Box<[u64]>);
impl Item {
    fn new(tag: u64) -> Self { Self(vec![tag,tag^90].into_boxed_slice()) }
}
fn call() -> u64 {
    EVENTS.with_borrow_mut(|s| {
        s.calls+=1;
        if s.calls==s.stop { panic!("producer stopped") }
        s.calls
    })
}
impl Clone for Item {
    fn clone(&self) -> Self { Item::new(self.0[0]+call()) }
}
impl Drop for Item {
    fn drop(&mut self) {
        assert_eq!(self.0[0]^90,self.0[1]);
        EVENTS.with_borrow_mut(|s| s.drops.push(self.0[0]));
    }
}
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let args:Vec<u64>=line.unwrap().split_whitespace().map(|s|s.parse().unwrap()).collect();
        let [n,cap,pivot,target,stop,method]=args[..] else {panic!()};
        EVENTS.with_borrow_mut(|s| *s=Events {stop,..Default::default()});
        #[cfg(ring)]
        let mut seq=VecDeque::with_capacity(cap as usize);
        #[cfg(not(ring))]
        let mut seq=Vec::with_capacity(cap as usize);
        #[cfg(ring)]
        {
            for id in (0..pivot).rev() { seq.push_front(Item::new(id)); }
            for id in pivot..n { seq.push_back(Item::new(id)); }
        }
        #[cfg(not(ring))]
        {
            assert_eq!(pivot,0);
            for id in 0..n { seq.push(Item::new(id)); }
        }
        let original:Vec<_>=seq.iter().map(|item| item.0.as_ptr()).collect();
        let mut seed_ptr=std::ptr::null();
        let outcome=catch_unwind(AssertUnwindSafe(|| {
            if method==0 {
                let seed=Item::new(60000);
                seed_ptr=seed.0.as_ptr();
                seq.resize(target as usize,seed);
            } else {
                seq.resize_with(target as usize,|| Item::new(50000+call()));
            }
        }));
        let calls=EVENTS.with_borrow(|s|s.calls);
        let phase=if outcome.is_ok(){1} else if calls==0{3} else{2};
        for (v,ptr) in seq.iter().zip(original) { assert_eq!(v.0.as_ptr(),ptr); }
        if method==0 && target>n && outcome.is_ok(){
            assert_eq!(seq[target as usize-1].0.as_ptr(),seed_ptr);
            assert!(seq.iter().take(target as usize-1).all(|v|v.0.as_ptr()!=seed_ptr));
        }
        let result=(seq.len() as u64)<<32 | calls<<3 | phase;
        print!("{result}");
        for v in &seq { print!(" {}",v.0[0]); }
        #[cfg(ring)]
        while let Some(v)=seq.pop_back() {drop(v);}
        #[cfg(not(ring))]
        while let Some(v)=seq.pop() {drop(v);}
        print!(" |");
        EVENTS.with_borrow(|s|for tag in &s.drops {print!(" {tag}");});
        println!();
    }
}
