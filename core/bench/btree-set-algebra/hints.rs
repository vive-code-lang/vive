use std::collections::BTreeSet;
use std::io::{self,BufRead};

fn observe<'a>(mut iter:impl Iterator<Item=&'a u64>+Clone,prefix:u64,copy:bool)->u64 {
    for _ in 0..prefix {
        if iter.next().is_none() {break;}
    }
    let before=iter.size_hint();
    let iter=if copy {iter.clone()} else {iter};
    assert_eq!(before,iter.size_hint());
    let (lower,upper)=(before.0,before.1.unwrap());
    let count=iter.count();
    assert!(lower<=count && count<=upper);
    ((lower as u64)<<42)|((upper as u64)<<21)|count as u64
}

fn main() {
    for line in io::stdin().lock().lines() {
        let xs:Vec<u64>=line.unwrap().split_whitespace().map(|v|v.parse().unwrap()).collect();
        let [n,m,a,b,s,t,op,flags,prefix]:[u64;9]=xs.try_into().unwrap();
        let build=|n:u64,base:u64,step:u64,reverse:bool| {
            let mut set=BTreeSet::new();
            for i in 0..n {
                let rank=if reverse {n-1-i} else {i};
                let offset = if flags & 16 == 0 {
                    rank.wrapping_mul(step)
                } else if (step >> rank) & 1 != 0 {
                    rank
                } else {
                    continue;
                };
                assert!(set.insert(base.wrapping_add(offset)));
            }
            set
        };
        let left=build(n,a,s,flags&1!=0);
        let right=build(m,b,t,flags&2!=0);
        let other=if flags&4!=0 {&left} else {&right};
        let copy=flags&8!=0;
        let answer=match op {
            0=>observe(left.union(other),prefix,copy),
            1=>observe(left.intersection(other),prefix,copy),
            2=>observe(left.difference(other),prefix,copy),
            _=>observe(left.symmetric_difference(other),prefix,copy),
        };
        println!("{answer}");
    }
}
