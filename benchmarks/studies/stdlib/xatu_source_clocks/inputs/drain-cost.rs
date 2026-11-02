unsafe extern "C" { fn xatu_drain_clock_start(); fn xatu_drain_clock_stop(); }

use std::collections::VecDeque;
#[cfg(owned)]
mod element {
    #[repr(C)] pub struct Item {id:u64,data:Box<[u64]>}
    const _:()=assert!(std::mem::size_of::<Item>()==24);
    pub fn make(id:u64)->Item {let tag=id&3;Item{id,data:Box::new([tag,tag^90])}}
    pub fn fold(h:u64,x:&Item)->u64 {h.wrapping_mul(33).wrapping_add(x.id).wrapping_mul(33).wrapping_add(x.data[0])}
}
#[cfg(not(owned))]
mod element {
    pub type Item=u64;
    pub fn make(id:u64)->Item {(id<<3)+(id&3)}
    pub fn fold(h:u64,x:&Item)->u64 {h.wrapping_mul(33).wrapping_add(x>>3).wrapping_mul(33).wrapping_add(x&7)}
}
use element::*;
#[inline(never)]
#[unsafe(no_mangle)]
pub fn xatu_drain(q:&mut VecDeque<Item>,lo:usize,hi:usize,style:u64,limit:u64,h:&mut u64){
    if lo>hi || hi>q.len(){*h=13;return;}
    let mut drain=q.drain(lo..hi);*h=11;
    for seen in 0..limit{
        *h=h.wrapping_mul(33).wrapping_add(drain.len() as u64);
        let back=style==1 || (style==2 && seen&1==1);
        let Some(x)=(if back{drain.next_back()}else{drain.next()}) else{break};
        *h=fold(*h,&x);
    }
    *h=h.wrapping_mul(33).wrapping_add(if drain.len()==0{7}else{9});
    drop(drain);
}
#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn vive_drain(cap:u64,n:u64,front:u64,lo:u64,hi:u64,style:u64,limit:u64,out:&mut u64)->bool{
    let mut q=VecDeque::with_capacity(cap as usize);
    for i in 0..n{
        if i<front{q.push_front(make(i))}else{q.push_back(make(i))}
    }
    let mut h=0;unsafe { xatu_drain_clock_start(); } xatu_drain(&mut q,lo as usize,hi as usize,style,limit,&mut h); unsafe { xatu_drain_clock_stop(); }
    h=h.wrapping_mul(33).wrapping_add(q.len() as u64);
    while let Some(x)=q.pop_front(){h=fold(h,&x)}
    *out=h;true
}
