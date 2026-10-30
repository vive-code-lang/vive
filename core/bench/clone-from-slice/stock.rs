#![forbid(unsafe_code)]
use std::cell::RefCell;
use std::io::{self,BufRead};
use std::panic::{catch_unwind,AssertUnwindSafe};

#[derive(Default)]
struct State {
    attempts: u64,
    deny: u64,
    visits: u64,
    halt: u64,
    mode: u64,
    drops: Vec<(u64,u64)>,
}
thread_local! { static STATE:RefCell<State>=RefCell::default(); }

fn attempt()->Option<u64> {
    STATE.with_borrow_mut(|s| {
        let id=s.attempts; s.attempts+=1;
        (id!=s.deny).then_some(id)
    })
}
struct Item { id:u64, data:Box<[u64;2]> }
impl Item {
    fn new(tag:u64)->Option<Self> {
        Some(Self{id:attempt()?,data:Box::new([tag,tag^90])})
    }
}
impl Clone for Item {
    fn clone(&self)->Self { Item::new(self.data[0]).expect("allocation denied") }
    fn clone_from(&mut self, other:&Self) {
        let (halt,mode)=STATE.with_borrow(|s|(s.visits==s.halt,s.mode));
        if halt { panic!("caller interrupted") }
        let original=self.data.as_ptr();
        if mode==1 {
            self.data.copy_from_slice(other.data.as_slice());
            assert_eq!(original,self.data.as_ptr());
        } else {
            let replacement=other.clone();
            assert_ne!(original,replacement.data.as_ptr());
            *self=replacement;
        }
        STATE.with_borrow_mut(|s|s.visits+=1);
    }
}
impl Drop for Item {
    fn drop(&mut self) {
        assert_eq!(self.data[1],self.data[0]^90);
        STATE.with_borrow_mut(|s|s.drops.push((self.id,self.data[0])));
    }
}
fn table(n:usize,base:u64)->Option<Vec<Item>> {
    if n>0 { attempt()?; }
    let mut v=Vec::with_capacity(n);
    for i in 0..n {
        match Item::new(base+i as u64) {
            Some(x)=>v.push(x),
            None=>{ while v.pop().is_some(){} return None }
        }
    }
    Some(v)
}

fn case(n:usize,m:usize,lo:usize,hi:usize)->Option<Vec<u64>> {
    let mut dest=table(n,2000)?;
    let Some(mut src)=table(m,1000) else {
        while dest.pop().is_some(){} return None
    };
    let edge=if let Some(range)=dest.get_mut(lo..hi) {
        let mismatched=range.len()!=src.len();
        match catch_unwind(AssertUnwindSafe(||range.clone_from_slice(&src))) {
            Ok(())=>11,
            Err(_) if mismatched=>13,
            Err(_)=>17,
        }
    } else { 13 };
    let visits=STATE.with_borrow(|s|s.visits);
    let mut image=vec![edge,visits];
    image.extend(dest.iter().chain(&src).map(|x|x.data[0]));
    while dest.pop().is_some(){}
    while src.pop().is_some(){}
    Some(image)
}

fn main() {
    std::panic::set_hook(Box::new(|_|{}));
    for line in io::stdin().lock().lines().map_while(Result::ok) {
        let args:Vec<i128>=line.split_whitespace().map(|x|x.parse().unwrap()).collect();
        let [n,m,lo,hi,halt,mode,deny]=args[..] else {panic!("invalid case")};
        STATE.with_borrow_mut(|s|*s=State{deny:deny as u64,halt:halt as u64,mode:mode as u64,..Default::default()});
        let result=case(n as usize,m as usize,lo as usize,hi as usize);
        STATE.with_borrow(|s|{
            print!("{} {} {} |",result.is_some() as u8,result.as_ref().map_or(0,|x|x[0]),s.attempts);
            if let Some(data)=result { for x in data { print!(" {x}"); } }
            print!(" |"); for (id,tag) in &s.drops { print!(" {id}:{tag}"); }
            println!();
        });
    }
}
