use std::io::{self, BufRead};
use std::ops::Bound::{Excluded, Included, Unbounded};

#[cfg(not(set_range))]
mod collection {
    pub type Tree = std::collections::BTreeMap<u64,Box<[u64;2]>>;
    pub fn insert(tree: &mut Tree, k: u64) { tree.insert(k,Box::new([k,k^90])); }
    pub fn fold(mut h: u64, (k,v): (&u64,&Box<[u64;2]>)) -> u64 {
        for w in [*k,v[0],v[1]] { h=h.wrapping_mul(33).wrapping_add(w); }
        h
    }
}
#[cfg(set_range)]
mod collection {
    pub type Tree = std::collections::BTreeSet<u64>;
    pub fn insert(tree: &mut Tree, k: u64) { tree.insert(k); }
    pub fn fold(h: u64, k: &u64) -> u64 { h.wrapping_mul(33).wrapping_add(*k) }
}
use collection::{Tree,insert,fold};

// Exercise the standard range directly, including its panic behavior on bad bounds.
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let clone=std::env::args().nth(1).as_deref()==Some("clone");
    for line in io::stdin().lock().lines() {
        let x: Vec<u64> = line.unwrap().split_whitespace().take(9).map(|s|s.parse().unwrap()).collect();
        let (n,mode,prune,lo,hi,flags,mask,limit,crash)=(x[0],x[1],x[2],x[3],x[4],x[5],x[6],x[7],x[8]);
        let key=|i:u64| if i+1==n {u64::MAX} else {3*i};
        let mut tree=Tree::new();
        for i in 0..n {
            let rank=if mode==0 {i} else if i%2==0 {i/2} else {n-i/2-1};
            insert(&mut tree,key(rank));
        }
        if prune!=0 {
            for i in (1..n).step_by(3) {tree.remove(&key(i));}
            for i in (1..n).step_by(6) {insert(&mut tree,3*i+1);}
        }
        let bound=|v,bit| if flags&bit==0 {Included(v)} else {Excluded(v)};
        let a=if flags&1!=0 {bound(lo,4)} else {Unbounded};
        let b=if flags&2!=0 {bound(hi,8)} else {Unbounded};
        let folded=std::panic::catch_unwind(|| {
            let mut range=tree.range((a,b));
            if clone {
                let reverse=flags&2!=0 || flags&3==0 && mask&1!=0;
                for _ in 0..limit {
                    let item=if reverse {range.next_back()} else {range.next()};
                    if item.is_none() {break;}
                }
                let copy=range.clone();
                if reverse {range.next_back();} else {range.next();}
                drop(range);
                return Some(if reverse {copy.rev().fold(7,fold)} else {copy.fold(7,fold)});
            }
            let mut h=7u64;
            let mut kept=None;
            for i in 0..limit {
                let next=if (mask>>(i%64))&1==0 {range.next()} else {range.next_back()};
                let Some(pair) = next else {
                    assert!(range.next().is_none() && range.next_back().is_none());break
                };
                if kept.is_none() {kept=Some(pair);if crash==1 {return None;}}
                h=fold(h,pair);
            }
            drop(range);
            if let Some(item)=kept {h=fold(h,item);}
            Some(h)
        });
        match folded {Ok(Some(h))=>println!("ok {h}"),Ok(None)=>println!("fault"),Err(_)=>println!("invalid")}
    }
}
