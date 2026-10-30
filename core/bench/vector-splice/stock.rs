use std::{collections::BTreeMap, io::{self, BufRead}, panic::{catch_unwind, AssertUnwindSafe}};

fn history(n: usize, m: usize, first: usize, stop: usize, mut tape: u64, auto_close: bool) -> Vec<u64> {
    let mut vec: Vec<_> = (1..=n as u64).map(Box::new).collect();
    let replacements: Vec<_> = (101..101+m as u64).map(Box::new).collect();
    let original: BTreeMap<_,_> = vec.iter().chain(&replacements).map(|v|(**v,&**v as *const u64)).collect();
    let encode = |kind: u64, item: Box<u64>| {
        assert_eq!(original[&*item], &*item as *const u64);
        (kind << 16) | *item
    };
    let mut events = Vec::new();
    if first > stop || stop > n {
        assert!(catch_unwind(AssertUnwindSafe(|| { vec.splice(first..stop, std::iter::empty()); })).is_err());
        events.push(3 << 16);
        events.extend(vec.into_iter().rev().map(|v|encode(4,v)));
        events.extend(replacements.into_iter().rev().map(|v|encode(6,v)));
        return events;
    }
    let mut splice = vec.splice(first..stop,replacements);
    while tape & 3 != 0 {
        let item = if tape & 3 == 1 { splice.next() } else { splice.next_back() };
        tape >>= 2;
        let Some(item) = item else { break };
        events.push(encode(1,item));
    }
    events.push((2 << 16) | splice.len() as u64);
    if !auto_close { events.extend(splice.by_ref().map(|v|encode(5,v))); }
    drop(splice);
    events.extend(vec.into_iter().rev().map(|v|encode(4,v)));
    events
}

fn main() {
    let auto_close = std::env::args().nth(1).as_deref() == Some("--auto-close");
    std::panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let a: Vec<u64> = line.unwrap().split_whitespace().map(|s|s.parse().unwrap()).collect();
        let [n,m,first,stop,tape] = a[..] else { panic!("expected splice history") };
        let result = history(n as usize,m as usize,first as usize,stop as usize,tape,auto_close);
        println!("{}",result.iter().map(u64::to_string).collect::<Vec<_>>().join(" "));
    }
}
