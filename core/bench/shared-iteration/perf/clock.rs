use std::collections::{HashMap, HashSet, VecDeque};
use std::hash::BuildHasherDefault;
use std::hint::black_box;
use std::time::Instant;

#[path = "../../owned-collections/word_hash.rs"]
mod word_hash;
use word_hash::WordHash;

type Work = unsafe extern "C" fn(u64,u64,u64,u64,*mut u64)->bool;
extern "C" {
    fn vive_deque(n:u64,m:u64,p:u64,old:u64,h:*mut u64)->bool;
    fn vive_map(n:u64,m:u64,p:u64,old:u64,h:*mut u64)->bool;
    fn vive_set(n:u64,m:u64,p:u64,old:u64,h:*mut u64)->bool;
}

fn key(i:u64)->u64 { i.wrapping_mul(2654435761).wrapping_add(109) }

#[inline(never)]
fn deque(n:u64,mixed:bool,passes:u64)->u64 {
    let mut q=VecDeque::with_capacity(n as usize);
    for i in 0..n { q.push_back(key(i)); }
    if mixed {
        for _ in 0..n/4 {
            let x=q.pop_front().unwrap();
            q.push_back(x);
        }
    }
    let mut h=7u64;
    for _ in 0..passes {
        let mut it=black_box(&q).iter();
        let mut i=0;
        loop {
            let item=if mixed && i%2!=0 { it.next_back() } else { it.next() };
            let Some(&v)=item else {break};
            h=h.wrapping_mul(33).wrapping_add(v).wrapping_add(it.len() as u64);
            i+=1;
        }
    }
    h
}

#[inline(never)]
fn map(n:u64,sparse:bool,passes:u64)->u64 {
    let cap=if sparse {8*n} else {n};
    let mut m=HashMap::<_,_,BuildHasherDefault<WordHash>>::with_capacity_and_hasher(cap as usize,Default::default());
    for i in 0..n { let k=key(i); m.insert(k,k^90); }
    if sparse { for i in 0..n { if i%4!=0 { m.remove(&key(i)).unwrap(); } } }
    let mut h=7u64;
    for _ in 0..passes {
        let mut it=black_box(&m).iter();
        while let Some((&k,&v))=it.next() {
            h=h.wrapping_add(k.wrapping_mul(33)).wrapping_add(v).wrapping_add(it.len() as u64);
        }
    }
    h
}

#[inline(never)]
fn set(n:u64,sparse:bool,passes:u64)->u64 {
    let cap=if sparse {8*n} else {n};
    let mut s=HashSet::<_,BuildHasherDefault<WordHash>>::with_capacity_and_hasher(cap as usize,Default::default());
    for i in 0..n { s.insert(key(i)); }
    if sparse { for i in 0..n { if i%4!=0 { s.take(&key(i)).unwrap(); } } }
    let mut h=7u64;
    for _ in 0..passes {
        let mut it=black_box(&s).iter();
        while let Some(&k)=it.next() { h=h.wrapping_add(k).wrapping_add(it.len() as u64); }
    }
    h
}

fn main() {
    let a:Vec<_>=std::env::args().collect();
    let native:Work=match a[1].as_str(){"deque"=>vive_deque,"map"=>vive_map,"set"=>vive_set,_=>unreachable!()};
    let control:fn(u64,bool,u64)->u64=match a[1].as_str(){"deque"=>deque,"map"=>map,"set"=>set,_=>unreachable!()};
    let (n,mode,passes,reps)=(a[3].parse().unwrap(),a[4].parse().unwrap(),a[5].parse().unwrap(),a[6].parse().unwrap());
    let start=Instant::now();
    let mut total=0u64;
    for _ in 0..reps {
        let h=if a[2]=="rust" {
            control(black_box(n),black_box(mode!=0),black_box(passes))
        } else {
            let mut out=0;
            let ok=unsafe{native(black_box(n),mode,passes,(a[2]=="raw") as u64,&mut out)};
            assert!(ok);
            out
        };
        total=total.wrapping_add(black_box(h));
    }
    println!("{} {}",start.elapsed().as_nanos(),total);
}
