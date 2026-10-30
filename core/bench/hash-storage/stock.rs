use std::collections::{HashMap,HashSet};
use std::io::{self,BufRead};

fn fold(h: u64, v: u64) -> u64 { h.wrapping_mul(33).wrapping_add(v) }

macro_rules! trace {
    ($table:expr, $put:expr, $has:expr, $reserve:expr, $n:expr, $holes:expr, $refill:expr) => {{
        let mut table = $table;
        let mut h = fold(7,u64::from(table.capacity() >= $reserve));
        for i in 0..$n { ($put)(&mut table,i); }
        if $holes != 0 {
            for i in (0..$n).step_by(if $holes==1 {2} else {1}) { table.remove(&i); }
        }
        h=fold(h,u64::from(table.is_empty()));
        h=fold(h,table.len() as u64);
        let before=table.capacity();
        table.clear();
        table.clear();
        h=fold(h,u64::from(table.capacity()>=before));
        h=fold(h,u64::from(table.is_empty()));
        h=fold(h,table.len() as u64);
        for i in 0..$refill { ($put)(&mut table,i); }
        h=fold(h,u64::from(table.is_empty()));
        h=fold(h,table.len() as u64);
        for i in 0..=$n.max($refill) { h=fold(h,u64::from(($has)(&table,&i))); }
        h
    }};
}

fn main() {
    for line in io::stdin().lock().lines() {
        let row:Vec<u64>=line.unwrap().split_whitespace().map(|p|p.parse().unwrap()).collect();
        let [kind,r,n,holes,refill]=row[..] else { unreachable!() };
        let cap=r as usize;
        let h=if kind==0 {
            trace!(HashMap::<u64,u64>::with_capacity(cap),|m:&mut HashMap<u64,u64>,i|m.insert(i,i^90),
                   HashMap::contains_key,cap,n,holes,refill)
        } else {
            trace!(HashSet::<u64>::with_capacity(cap),HashSet::insert,HashSet::contains,cap,n,holes,refill)
        };
        println!("{h}");
    }
}
