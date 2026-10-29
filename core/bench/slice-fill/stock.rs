#![forbid(unsafe_code)]
use std::cell::RefCell;
use std::io::{self,BufRead};
use std::panic::{catch_unwind,AssertUnwindSafe};

#[derive(Default)]
struct State {
    next: usize, calls: usize, made: usize, halt: usize, mode: usize,
    drops: Vec<(usize,u64)>, seen: Vec<usize>, clones: usize,
}
thread_local! { static STATE: RefCell<State> = RefCell::default(); }
struct Item { id:usize, words:Box<[u64;2]> }
impl Item {
    fn new(tag:u64)->Self {
        let id=STATE.with_borrow_mut(|s| {let id=s.next;s.next+=1;id});
        Self{id,words:Box::new([tag,tag^90])}
    }
}
impl Drop for Item {
    fn drop(&mut self) {
        assert_eq!(self.words[1],self.words[0]^90);
        STATE.with_borrow_mut(|s|s.drops.push((self.id,self.words[0])));
    }
}
impl Clone for Item {
    fn clone(&self)->Self {
        STATE.with_borrow_mut(|s|s.clones+=1);
        Self::new(self.words[0])
    }
    fn clone_from(&mut self,src:&Self) {
        let (halt,mode)=STATE.with_borrow_mut(|s| {
            s.calls+=1;s.seen.push(self.id);(s.made==s.halt,s.mode)
        });
        if halt {panic!("stop clone_from")}
        if mode==1 {
            let address=self.words.as_ptr();
            self.words.copy_from_slice(src.words.as_ref());
            assert_eq!(self.words.as_ptr(),address);
        } else {
            let replacement=src.clone();
            assert_ne!(self.words.as_ptr(),replacement.words.as_ptr());
            *self=replacement;
        }
        STATE.with_borrow_mut(|s|s.made+=1);
    }
}
fn fold(h:u64,x:u64)->u64 {h.wrapping_mul(33).wrapping_add(x)}
fn owners(n:usize,lo:usize,hi:usize,mode:usize,halt:usize) {
    STATE.with_borrow_mut(|s|*s=State{next:usize::from(n!=0),mode,halt,..State::default()});
    let mut values:Vec<Item>=(0..n).map(|i|Item::new((i&3) as u64)).collect();
    let backing=values.as_ptr();
    let original:Vec<_>=values.iter().map(|x|(x.id,x.words.as_ptr())).collect();
    let mut seed=(mode!=0).then(||Item::new(19));
    let seed_id=seed.as_ref().map(|x|(x.id,x.words.as_ptr()));
    let edge=if let Some(span)=values.get_mut(lo..hi) {
        let work=catch_unwind(AssertUnwindSafe(|| {
            if mode==0 {
                span.fill_with(|| {
                    let (index,fail)=STATE.with_borrow_mut(|s| {s.calls+=1;(s.made,s.made==s.halt)});
                    if fail {panic!("stop generator")}
                    let produced=Item::new(32+index as u64);
                    STATE.with_borrow_mut(|s|s.made+=1);produced
                });
            } else {
                span.fill(seed.take().unwrap());
            }
        }));
        if work.is_ok(){11}else{17}
    } else {13};
    drop(seed);
    assert_eq!(backing,values.as_ptr());
    let made=STATE.with_borrow(|s|s.made);
    for (i,v) in values.iter().enumerate() {
        if v.id==original[i].0 {assert_eq!(v.words.as_ptr(),original[i].1);}
        if let Some((id,ptr))=seed_id {
            if v.id==id {assert!(lo<hi && edge==11 && i==hi-1);assert_eq!(v.words.as_ptr(),ptr);}
        }
    }
    let mut h=fold(edge,made as u64);
    let survivors:Vec<_>=values.iter().map(|x|(x.id,x.words[0])).collect();
    while let Some(x)=values.pop(){h=fold(h,x.words[0]);}
    STATE.with_borrow(|s| {
        print!("{h} {edge} {made} {} {} {}|",s.next,s.calls,s.clones);
        for (id,tag) in survivors {print!(" {id},{tag}");}
        print!("|");for (id,tag) in &s.drops {print!(" {id},{tag}");}
        print!("|");for id in &s.seen {print!(" {id}");}println!();
    });
}
fn main() {
    std::panic::set_hook(Box::new(|_|{}));
    for line in io::stdin().lock().lines() {
        let row:Vec<u64>=line.unwrap().split_whitespace().map(|x|x.parse().unwrap()).collect();
        if row[0]==0 {
            let n=row[1] as usize;
            let mut values:Vec<u64>=(0..n).map(|i|(i&3) as u64).collect();
            let edge=if let Some(span)=values.get_mut(row[2] as usize..row[3] as usize) {span.fill(row[4]);11}else{13};
            println!("{}",values.iter().rev().fold(edge,|h,v|fold(h,*v)));
        } else {
            owners(row[1] as usize,row[2] as usize,row[3] as usize,row[4] as usize,row[5] as usize);
        }
    }
}
