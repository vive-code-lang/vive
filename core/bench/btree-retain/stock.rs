use std::collections::{BTreeMap,BTreeSet};
use std::io::{self,BufRead};
use std::panic::{catch_unwind,AssertUnwindSafe};

fn order_key(n: u64, shape: u64, i: u64) -> u64 {
    match shape {
        0 => i+1,
        1 => n-i,
        _ if i%2==0 => i/2+1,
        _ => n-i/2,
    }
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let fields: Vec<u64> = line.unwrap().split_whitespace().map(|x|x.parse().unwrap()).collect();
        let [kind,n,shape,mask,halt] = fields[..] else { panic!("bad case") };
        let mut trace = Vec::new();
        let mut note = |kind: u64,key: u64,value: u64| trace.push((kind << 60) | (key << 32) | value);
        let mut ordinal = 0;
        let stopped;
        if kind == 0 {
            let mut tree = BTreeMap::new();
            for i in 0..n {
                let key = order_key(n,shape,i);
                assert!(tree.insert(key,key*3).is_none());
            }
            stopped = catch_unwind(AssertUnwindSafe(|| tree.retain(|key,value| {
                *value += 100000+ordinal;
                note(1,*key,*value);
                if ordinal==halt { panic!("partial"); }
                ordinal += 1;
                let keep = ((mask >> (key & 7)) & 1) != 0;
                if !keep { note(2,*key,*value); }
                keep
            }))).is_err();
            assert!(tree.insert(n+17,71).is_none() && tree.insert(n+18,72).is_none());
            for key in 1..=n {
                match tree.get(&key) {
                    Some(&v) => note(3,key,v),
                    None => note(4,key,0),
                }
            }
            let mut front = true;
            while let Some((k,v)) = if front { tree.pop_first() } else { tree.pop_last() } {
                note(5,k,v);
                front = !front;
            }
        } else {
            let mut tree = BTreeSet::new();
            for i in 0..n { assert!(tree.insert(order_key(n,shape,i))); }
            stopped = catch_unwind(AssertUnwindSafe(|| tree.retain(|key| {
                note(1,*key,0);
                if ordinal==halt { panic!("partial"); }
                ordinal += 1;
                let keep = ((mask >> (key & 7)) & 1) != 0;
                if !keep { note(2,*key,0); }
                keep
            }))).is_err();
            assert!(tree.insert(n+17) && tree.insert(n+18));
            let mut front = true;
            while let Some(k) = if front { tree.pop_first() } else { tree.pop_last() } {
                note(5,k,0);
                front = !front;
            }
        }
        print!("{}", u8::from(stopped));
        for v in trace { print!(" {v}"); }
        println!();
    }
}
