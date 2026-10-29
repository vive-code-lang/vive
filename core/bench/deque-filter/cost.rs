#![deny(unsafe_op_in_unsafe_fn)]
use std::collections::VecDeque;

#[cfg(owned)]
mod elements {
    #[repr(C)]
    pub struct Item { pub id:u64, data:Box<[u64]> }
    const _:()=assert!(std::mem::size_of::<Item>()==24);
    pub fn make(id:u64,tag:u64)->Item { Item{id,data:Box::new([tag,tag^90])} }
    pub fn tag(x:&Item)->u64 { x.data[0] }
    pub fn identity(x:&Item)->u64 { x.id }
    pub fn revise(x:&mut Item,mode:u64) {
        let t=tag(x)^1;
        if mode==2 { *x=make(x.id,t); } else { x.data[0]=t; x.data[1]=t^90; }
    }
}
#[cfg(not(owned))]
mod elements {
    pub type Item=u64;
    pub fn make(id:u64,tag:u64)->Item { id*8+tag }
    pub fn tag(x:&Item)->u64 { x&7 }
    pub fn identity(x:&Item)->u64 { x>>3 }
    pub fn revise(x:&mut Item,_mode:u64) { *x^=1; }
}
use elements::*;
fn keep(tag:u64, pred:u64)->bool {
    match pred { 0=>true,1=>false,2=>tag&1==0,_=>tag!=1 }
}
#[inline(never)]
#[unsafe(no_mangle)]
pub fn xatu_filter(q:&mut VecDeque<Item>,limit:u64,pred:u64,mode:u64,h:&mut u64) {
    let mut seen=0;
    if mode==0 {
        q.retain(|x| {
            if seen==limit { return true }
            seen+=1;*h=h.wrapping_mul(33).wrapping_add(tag(x));
            keep(tag(x),pred)
        });
    } else {
        q.retain_mut(|x| {
            if seen==limit { return true }
            seen+=1;*h=h.wrapping_mul(33).wrapping_add(tag(x));
            revise(x,mode);
            keep(tag(x),pred)
        });
    }
    *h=h.wrapping_mul(33).wrapping_add(seen);
}
#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn vive_retained(cap:u64,n:u64,front:u64,limit:u64,pred:u64,mode:u64,out:&mut u64)->bool {
    let mut q=VecDeque::with_capacity(cap as usize);
    for i in 0..n {
        let x=make(i,i&3);
        if i<front { q.push_front(x); } else { q.push_back(x); }
    }
    let mut h=11;
    xatu_filter(&mut q,limit,pred,mode,&mut h);
    h=h.wrapping_mul(33).wrapping_add(q.len() as u64);
    while let Some(x)=q.pop_front() {
        h=h.wrapping_mul(33).wrapping_add(identity(&x)).wrapping_mul(33).wrapping_add(tag(&x));
    }
    *out=h;true
}
