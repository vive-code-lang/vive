#[cfg(natural_meter)]
extern "C" {
    fn select_start();
    fn select_stop();
    fn natural_visits() -> u32;
}
use std::{cell::RefCell,cmp::Ordering,io::{self,BufRead},panic::{catch_unwind,AssertUnwindSafe}};
struct Resident{rank:u64,id:u64,owner:Box<[u64;2]>}
impl PartialEq for Resident {fn eq(&self,other:&Self)->bool{self.rank==other.rank}}
impl Eq for Resident {}
impl Ord for Resident {fn cmp(&self,other:&Self)->Ordering{self.rank.cmp(&other.rank)}}
impl PartialOrd for Resident {fn partial_cmp(&self,other:&Self)->Option<Ordering>{Some(self.cmp(other))}}
struct Cached<'a>{rank:u64,id:u64,ticket:Box<[u64;2]>,dropped:&'a RefCell<Vec<u64>>}
impl PartialEq for Cached<'_>{fn eq(&self,other:&Self)->bool{self.rank==other.rank}}
impl Eq for Cached<'_>{}
impl Ord for Cached<'_>{fn cmp(&self,other:&Self)->Ordering{self.rank.cmp(&other.rank)}}
impl PartialOrd for Cached<'_>{fn partial_cmp(&self,other:&Self)->Option<Ordering>{Some(self.cmp(other))}}
impl Drop for Cached<'_>{fn drop(&mut self){
    assert_eq!(*self.ticket,[self.id,self.id^90]);
    self.dropped.borrow_mut().push(self.id);
}}
fn main(){
    std::panic::set_hook(Box::new(|_|{}));
    let mode=std::env::args().nth(1);
    let natural=mode.as_deref()==Some("natural");
    let stable=mode.as_deref()==Some("stable");
    let cached=mode.as_deref()==Some("cached");
    for line in io::stdin().lock().lines(){
        let xs:Vec<u64>=line.unwrap().split_whitespace().map(|v|v.parse().unwrap()).collect();
        let (n,cut,half,shape,rev,block)=(xs[0],xs[1],xs[2],xs[3],xs[4],xs[5]);
        let mut all:Vec<Resident>=(0..n).map(|i|{
            let id=i+1;let rank=match shape{0=>i,1=>n-i,2=>(i*11939+17)%23,3=>1,_=>i.min(n-i)};
            Resident{rank,id,owner:Box::new([id,id^90])}
        }).collect();
        let originals:Vec<_>=all.iter().map(|x|x.owner.as_ptr()).collect();
        let mut projected=Vec::new();
        let dropped=RefCell::new(Vec::new());
        let ok=if cut>n{false}else{
            let (left,right)=all.split_at_mut(cut as usize);
            let child=if half==0{left}else{right};
            let compare = |a: &Resident, b: &Resident| {
                if a.id==block || b.id==block{panic!("refused")}
                let order=a.rank.cmp(&b.rank);if rev==0{order}else{order.reverse()}
            };
            catch_unwind(AssertUnwindSafe(|| {
                if natural {
                    #[cfg(natural_meter)]
                    unsafe { select_start(); }
                    match xs[4] {
                        5 => child.sort(),
                        6 => child.sort_unstable(),
                        7 => {child.select_nth_unstable(xs[5] as usize);},
                        _ => unreachable!(),
                    }
                    #[cfg(natural_meter)]
                    unsafe { select_stop(); assert_eq!(natural_visits(), 1); }
                } else if cached {
                    child.sort_by_cached_key(|item| {
                        projected.push(item.id);
                        if item.id==block {panic!("refused")}
                        Cached{rank:if rev==0{item.rank}else{!item.rank},id:item.id,
                               ticket:Box::new([item.id,item.id^90]),dropped:&dropped}
                    });
                } else if let Some(&rank) = xs.get(6) {
                    child.select_nth_unstable_by(rank as usize, compare);
                } else if stable {
                    child.sort_by(compare);
                } else {
                    child.sort_unstable_by(compare);
                }
            })).is_ok()
        };
        print!("{}",ok as u8);
        for item in all.iter(){
            assert_eq!(item.owner.as_ptr(),originals[(item.id-1) as usize]);
            assert_eq!(*item.owner,[item.id,item.id^90]);
            print!(" {}",item.id);
        }
        if cached {
            print!(" |");
            for id in projected {print!(" {id}")}
            print!(" |");
            for id in dropped.into_inner() {print!(" {id}")}
        }
        println!();
    }
}
