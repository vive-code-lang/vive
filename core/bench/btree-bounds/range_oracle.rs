use std::collections::BTreeMap;
use std::io::{self, BufRead};
use std::ops::Bound::{Excluded, Included, Unbounded};

// Exercise the standard range directly, including its panic behavior on bad bounds.
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let x: Vec<u64> = line.unwrap().split_whitespace().take(9).map(|s|s.parse().unwrap()).collect();
        let (n,mode,prune,lo,hi,flags,mask,limit,crash)=(x[0],x[1],x[2],x[3],x[4],x[5],x[6],x[7],x[8]);
        let key=|i:u64| if i+1==n {u64::MAX} else {3*i};
        let mut tree=BTreeMap::new();
        for i in 0..n {
            let rank=if mode==0 {i} else if i%2==0 {i/2} else {n-i/2-1};
            let k=key(rank);tree.insert(k,Box::new([k,k^90]));
        }
        if prune!=0 {
            for i in (1..n).step_by(3) {tree.remove(&key(i));}
            for i in (1..n).step_by(6) {let k=3*i+1;tree.insert(k,Box::new([k,k^90]));}
        }
        let bound=|v,bit| if flags&bit==0 {Included(v)} else {Excluded(v)};
        let a=if flags&1!=0 {bound(lo,4)} else {Unbounded};
        let b=if flags&2!=0 {bound(hi,8)} else {Unbounded};
        let folded=std::panic::catch_unwind(|| {
            let mut range=tree.range((a,b));
            let mut h=7u64;
            let mut kept=None;
            for i in 0..limit {
                let next=if (mask>>(i%64))&1==0 {range.next()} else {range.next_back()};
                let Some(pair) = next else {
                    assert!(range.next().is_none() && range.next_back().is_none());break
                };
                if kept.is_none() {kept=Some(pair);if crash==1 {return None;}}
                for v in [*pair.0,pair.1[0],pair.1[1]] {h=h.wrapping_mul(33).wrapping_add(v);}
            }
            drop(range);
            if let Some((k,v))=kept {for w in [*k,v[0],v[1]] {h=h.wrapping_mul(33).wrapping_add(w);}}
            Some(h)
        });
        match folded {Ok(Some(h))=>println!("ok {h}"),Ok(None)=>println!("fault"),Err(_)=>println!("invalid")}
    }
}
