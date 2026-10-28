use std::collections::{HashMap, HashSet};
use std::io::{self, BufRead};

fn run(family:u64, cap:usize, n:u64, holes:u64, take:usize, refill:u64, resize:bool) -> u64 {
    let live = |k:u64| holes==0 || (holes==1 && k%2==1);
    let (old, read, again) = if family==0 {
        let mut m=HashMap::with_capacity(cap);
        for i in 0..n { m.insert(i,i^90); }
        m.retain(|&k,_|live(k));
        if resize { if holes==0 { m.reserve(40); } else { m.shrink_to_fit(); } }
        let (old,before)=(m.len(),m.capacity());
        let mut d=m.drain(); let mut unique=HashSet::new(); let mut read=0;
        for (k,v) in d.by_ref().take(take) {
            assert!(k<n && live(k) && v==k^90 && unique.insert(k)); read+=1;
        }
        assert_eq!(d.len(),old-read); drop(d);
        assert!(m.is_empty() && m.capacity()>=before);
        for i in 0..refill { assert!(m.insert(i,i^90).is_none()); }
        (old,read,m.len())
    } else {
        let mut s=HashSet::with_capacity(cap);
        s.extend(0..n);s.retain(|&k|live(k));
        if resize { if holes==0 { s.reserve(40); } else { s.shrink_to_fit(); } }
        let (old,before)=(s.len(),s.capacity());
        let mut d=s.drain(); let mut unique=HashSet::new(); let mut read=0;
        for k in d.by_ref().take(take) {
            assert!(k<n && live(k) && unique.insert(k));read+=1;
        }
        assert_eq!(d.len(),old-read);drop(d);
        assert!(s.is_empty() && s.capacity()>=before);
        for i in 0..refill { assert!(s.insert(i)); }
        (old,read,s.len())
    };
    let digest = [old,read,1,again].into_iter().fold(7u64,|h,x|h.wrapping_mul(33).wrapping_add(x as u64));
    if resize { digest*33+3 } else { digest }
}
fn main() {
    for ln in io::stdin().lock().lines() {
        let v:Vec<u64>=ln.unwrap().split_whitespace().map(|s|s.parse().unwrap()).collect();
        println!("{}",run(v[0],v[1] as usize,v[2],v[3],v[4] as usize,v[5],v.get(6)==Some(&1)));
    }
}
