use std::cell::RefCell;
use std::io::{self, BufRead};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::rc::Rc;

#[derive(Default)]
struct Log {
    fail: Option<usize>,
    visits: Vec<usize>,
    made: Vec<usize>,
    drops: Vec<usize>,
}
struct Item {
    words: Box<[u64]>,
    log: Rc<RefCell<Log>>,
}
impl Item {
    fn new(tag: u64, log: &Rc<RefCell<Log>>) -> Self {
        Self {words: vec![tag,tag^90].into_boxed_slice(), log: Rc::clone(log)}
    }
    fn address(&self) -> usize { self.words.as_ptr() as usize }
}
impl Clone for Item {
    fn clone(&self) -> Self {
        let mut log=self.log.borrow_mut();
        let index=log.visits.len();
        log.visits.push(self.address());
        assert_ne!(log.fail,Some(index),"requested clone interruption");
        let next=Self {words:self.words.clone(),log:Rc::clone(&self.log)};
        assert_ne!(next.address(),self.address());
        log.made.push(next.address());
        next
    }
}
impl Drop for Item {
    fn drop(&mut self) {self.log.borrow_mut().drops.push(self.address());}
}
fn owners(a: &[u64]) {
    let (n,first,stop,extend,prefix,limit,fail)=(a[0] as usize,a[1] as usize,a[2] as usize,a[3]!=0,
        a[4] as usize,a[5] as usize,a[6]);
    let log=Rc::new(RefCell::new(Log::default()));
    let source: Vec<_>=(0..n).map(|i|Item::new(i as u64,&log)).collect();
    let Some(view)=source.get(first..stop) else { println!("0 0 0 0 0 0");return; };
    let input=&view[..limit.min(view.len())];
    if fail!=u64::MAX {log.borrow_mut().fail=Some(fail as usize);}
    let mut dest=Vec::new();
    if extend {dest.extend((0..prefix).map(|i|Item::new(64+i as u64,&log)));}
    let complete=catch_unwind(AssertUnwindSafe(|| {
        if extend {dest.extend_from_slice(input);} else {dest=input.to_vec();}
    })).is_ok();
    let state=log.borrow();
    let completed=state.made.len();
    assert_eq!(state.visits, input.iter().take(completed+usize::from(!complete)).map(Item::address).collect::<Vec<_>>());
    if !complete && !extend {
        let mut made=state.made.clone();made.sort();
        let mut drops=state.drops.clone();drops.sort();
        assert_eq!(drops,made);assert!(dest.is_empty());
    } else {
        assert!(state.drops.is_empty());
        let appended=&dest[if extend {prefix}else{0}..];
        assert_eq!(appended.iter().map(Item::address).collect::<Vec<_>>(),state.made);
        for (a,b) in appended.iter().zip(input) {assert_eq!(a.words,b.words);assert_ne!(a.address(),b.address());}
    }
    let d=dest.iter().rev().fold(dest.len() as u64, |h,x|h.wrapping_mul(33).wrapping_add(x.words[0]));
    println!("1 {} {} {} {} {}",u8::from(complete),d,dest.len(),completed,state.drops.len());
}

fn words(a: &[u64]) {
    let (n,first,stop,copies,one)=(a[0] as usize,a[1] as usize,a[2] as usize,a[3] as usize,a[4]!=0);
    let src: Vec<u64>=(0..n).map(|i|i as u64+7).collect();
    let Some(view)=src.get(first..stop) else {println!("0 0");return;};
    let copied=catch_unwind(||if one {view.to_vec()} else {view.repeat(copies)});
    match copied {
        Ok(v)=>println!("1 {}",v.iter().rev().fold(v.len() as u64,|h,&x|h.wrapping_mul(33).wrapping_add(x))),
        Err(_)=>println!("0 0"),
    }
}
fn main() {
    std::panic::set_hook(Box::new(|_|{}));
    for line in io::stdin().lock().lines() {
        let a: Vec<u64>=line.unwrap().split_whitespace().map(|s|s.parse().unwrap()).collect();
        if a[0]==0 {words(&a[1..]);} else {owners(&a[1..]);}
    }
}
