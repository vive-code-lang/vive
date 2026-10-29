#![forbid(unsafe_code)]
use std::cell::RefCell;
use std::collections::VecDeque;
use std::io::{self,BufRead};
use std::panic::{catch_unwind,AssertUnwindSafe};
thread_local! {static RELEASES:RefCell<Vec<usize>>=const{RefCell::new(Vec::new())};}
struct Item {id:usize, payload:Box<[u64;2]>}
impl Drop for Item {
    fn drop(&mut self){
        assert_eq!(self.payload[1],self.payload[0]^90);
        RELEASES.with_borrow_mut(|v|v.push(self.id));
    }
}
fn mix(h:u64,x:u64)->u64 { h.wrapping_mul(33).wrapping_add(x) }
fn main(){
    std::panic::set_hook(Box::new(|_|{}));
    for line in io::stdin().lock().lines(){
        let row:Vec<usize>=line.unwrap().split_whitespace().map(|v|v.parse().unwrap()).collect();
        let [cap,n,front,lo,hi,style,limit]=row[..] else{unreachable!()};
        let mut q=VecDeque::with_capacity(cap);
        let mut addresses=Vec::new();
        for i in 0..n{
            let tag=(i&3) as u64;
            let x=Item{id:i,payload:Box::new([tag,tag^90])};
            addresses.push(x.payload.as_ptr());
            if i<front {q.push_front(x)}else{q.push_back(x)}
        }
        let capacity=q.capacity();
        let mut h=11;
        let mut seen=Vec::new();
        let outcome=catch_unwind(AssertUnwindSafe(|| {
            let mut drain=q.drain(lo..hi);
            while seen.len()<limit {
                h=mix(h,drain.len() as u64);
                let back=style==1 || (style==2 && seen.len()%2==1);
                let x=if back{drain.next_back()}else{drain.next()};
                let Some(x)=x else{break};
                assert_eq!(x.payload.as_ptr(),addresses[x.id]);
                h=mix(mix(h,x.id as u64),x.payload[0]);
                seen.push(x.id);
            }
            h=mix(h,if drain.len()==0{7}else{9});
            drop(drain);
        }));
        if outcome.is_err(){assert!(lo>hi || hi>n);h=13;}
        assert_eq!(capacity,q.capacity());
        h=mix(h,q.len() as u64);
        let mut survivors=Vec::new();
        while let Some(x)=q.pop_front(){
            assert_eq!(x.payload.as_ptr(),addresses[x.id]);
            h=mix(mix(h,x.id as u64),x.payload[0]);
            survivors.push(x.id);
        }
        print!("{h}|");for id in seen {print!(" {id}");}
        print!("|");for id in survivors {print!(" {id}");}
        print!("|");RELEASES.with_borrow_mut(|v|for x in v.drain(..){print!(" {x}");});println!();
    }
}
