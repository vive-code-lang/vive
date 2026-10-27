use std::cmp::Ordering;
use std::collections::BTreeSet;

struct Key { rank: u64, payload: Box<u64> }
impl PartialEq for Key { fn eq(&self, other: &Self) -> bool { self.rank == other.rank } }
impl Eq for Key {}
impl PartialOrd for Key { fn partial_cmp(&self, other: &Self) -> Option<Ordering> { Some(self.cmp(other)) } }
impl Ord for Key { fn cmp(&self, other: &Self) -> Ordering { self.rank.cmp(&other.rank) } }

fn build(n: u64, base: u64, step: u64, side: u64, reverse: bool) -> BTreeSet<Key> {
    let mut out = BTreeSet::new();
    for i in 0..n {
        let index = if reverse { n-1-i } else { i };
        let rank = base.wrapping_add(step.wrapping_mul(index));
        assert!(out.insert(Key { rank, payload: Box::new(rank.wrapping_mul(3).wrapping_add(side)) }));
    }
    out
}

fn mix(h: u64, x: u64) -> u64 { h.wrapping_mul(33).wrapping_add(x) }
fn fold(h: u64, item: &Key) -> u64 { mix(mix(h,item.rank),*item.payload) }

fn observe<'a>(mut iter: impl Iterator<Item=&'a Key>, limit: u64) -> u64 {
    let mut h = 7;
    if limit == 0 { return mix(h,224); }
    let Some(held) = iter.next() else {
        assert!(iter.next().is_none());
        return mix(h,225);
    };
    h = fold(h,held);
    let mut count = 1;
    let mark = loop {
        if count == limit { break 224; }
        let Some(key) = iter.next() else {
            assert!(iter.next().is_none());
            break 225;
        };
        h = fold(h,key);
        count += 1;
    };
    drop(iter);
    fold(mix(h, mark), held)
}

#[cfg(any(not(vive_clock),vive_clone_clock))]
fn observe_clone<'a>(mut iter: impl Iterator<Item=&'a Key> + Clone, limit: u64) -> u64 {
    let mut h=7;
    for key in iter.by_ref().take(limit as usize) { h=fold(h,key); }
    let mut copy=iter.clone();
    let held=copy.next();
    if let Some(key)=held { h=fold(h,key); }
    h=iter.fold(mix(h,61),fold);
    h=copy.fold(mix(h,62),fold);
    held.map_or(h,|key| fold(h,key))
}

#[cfg(any(not(vive_clock),vive_clone_clock))]
fn observe_forks<'a>(mut iter: impl Iterator<Item=&'a Key> + Clone, width: u64) -> u64 {
    let mut h=7;
    while let Some(key)=iter.next() {
        h=fold(h,key);
        if width!=0 {
            h=iter.clone().take(width as usize).fold(h,fold);
        }
        h=fold(h,key);
    }
    h
}

#[cfg(any(not(vive_clock),vive_clone_clock))]
fn clone_lifecycle([n,m,x,y,s,t,op,flags,limit]: [u64;9]) -> u64 {
    let a=build(n,x,s,1,flags&1!=0);
    let b=build(m,y,t,2,flags&2!=0);
    let other=if flags&4==0 { &b } else { &a };
    let result=match op {
        0=>observe_clone(a.union(other),limit),
        1=>observe_clone(a.intersection(other),limit),
        2=>observe_clone(a.difference(other),limit),
        3=>observe_clone(a.symmetric_difference(other),limit),
        4=>observe_forks(a.union(other),limit),
        5=>observe_forks(a.intersection(other),limit),
        6=>observe_forks(a.difference(other),limit),
        7=>observe_forks(a.symmetric_difference(other),limit),
        _=>unreachable!(),
    };
    for key in b { drop(key.payload); }
    for key in a { drop(key.payload); }
    result
}

fn lifecycle([n,m,x,y,s,t,op,flags,limit]: [u64;9]) -> u64 {
    let a = build(n,x,s,1,flags&1!=0);
    let b = build(m,y,t,2,flags&2!=0);
    let other = if flags&4==0 { &b } else { &a };
    let result = match op {
        0 => observe(a.union(other), limit),
        1 => observe(a.intersection(other), limit),
        2 => observe(a.difference(other), limit),
        3 => observe(a.symmetric_difference(other), limit),
        4 => 7,
        _ => unreachable!(),
    };
    for key in b { drop(key.payload); }
    for key in a { drop(key.payload); }
    result
}

#[cfg(vive_clock)]
#[no_mangle]
pub extern "C" fn run_set_algebra(n: u64, mode: u64, out: &mut u64) -> bool {
    let (scenario, variant) = (mode/5, mode%5);
    let op = if variant==0 { 4 } else { variant-1 };
    let (mut left, mut right, mut a0, mut b0, mut sa, mut sb, mut limit) =
        (n, n, 0, 1, 2, 2, u64::MAX);
    match scenario {
        0 => (),
        1 => b0=0,
        2 => { right=n.div_ceil(32); b0=2; sb=64; },
        3 => { left=n.div_ceil(32); a0=2; sa=64; b0=0; },
        4 => b0=2*n,
        _ => limit=8,
    }
    *out = lifecycle([left,right,a0,b0,sa,sb,op,1,limit]);
    true
}

#[cfg(vive_clone_clock)]
#[no_mangle]
pub extern "C" fn run_clone_clock(n:u64,mode:u64,out:&mut u64)->bool {
    let scenario=mode/4;
    let mut op=mode%4;
    let (mut m,mut b,mut sb,mut limit)=(n,1,2,0);
    match scenario {
        0=>(),
        1=>{b=0;limit=n/2;},
        2=>{m=n.div_ceil(32);b=2;sb=64;},
        3=>limit=2*n,
        _=>{op+=4;b=0;limit=match scenario {4=>0,5=>1,_=>8};},
    }
    *out=clone_lifecycle([n,m,0,b,2,sb,op,1,limit]);
    true
}

#[cfg(not(vive_clock))]
fn main() {
    use std::io::{self, BufRead};
    let run=if std::env::args().nth(1).as_deref()==Some("clone") { clone_lifecycle } else { lifecycle };
    for line in io::stdin().lock().lines() {
        let v: Vec<u64> = line.unwrap().split_whitespace().map(|x| x.parse().unwrap()).collect();
        println!("{}", run(v.try_into().unwrap()));
    }
}

#[cfg(vive_hint_clock)]
fn consume_hints<'a>(mut iter: impl Iterator<Item=&'a Key>, each: bool) -> u64 {
    fn mix_size(mut h: u64, bounds: (usize, Option<usize>)) -> u64 {
        h = mix(h, bounds.0 as u64);
        mix(h, bounds.1.unwrap() as u64)
    }
    let mut h = mix_size(7, iter.size_hint());
    while let Some(key) = iter.next() {
        h = fold(h, key);
        if each { h = mix_size(h, iter.size_hint()); }
    }
    h
}

#[cfg(vive_hint_clock)]
#[no_mangle]
pub extern "C" fn run_hint_client(n: u64, mode: u64, out: &mut u64) -> bool {
    let scenario = (mode % 20) / 4;
    let each = mode >= 20;
    let (na,nb,a0,b0,sa,sb) = match scenario {
        0 => (n,n,0,1,2,2), 1 => (n,n,0,0,2,2),
        2 => (n,n.div_ceil(32),0,2,2,64), 3 => (n.div_ceil(32),n,2,0,64,2),
        _ => (n,n,0,n.wrapping_sub(1).wrapping_mul(2),2,2)
    };
    let left = build(na,a0,sa,1,true);
    let right = build(nb,b0,sb,2,false);
    *out = match mode % 4 {
        0 => consume_hints(left.union(&right),each),
        1 => consume_hints(left.intersection(&right),each),
        2 => consume_hints(left.difference(&right),each),
        _ => consume_hints(left.symmetric_difference(&right),each)
    };
    for key in right { drop(key.payload); }
    for key in left { drop(key.payload); }
    true
}
