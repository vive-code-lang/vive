#![forbid(unsafe_code)]
use std::cell::Cell;
use std::io::{self, BufRead};

fn run(a: &[u64]) {
    let data: Vec<_> = (0..a[0]).map(|x| Box::new([x,x ^ 90])).collect();
    let first = a[1] as usize;
    let Some(slice) = first.checked_add(a[2] as usize).and_then(|end| data.get(first..end)) else {
        println!("0 0\n\n");
        return;
    };
    let hash = Cell::new(7u64);
    let fold = |v| hash.set(hash.get().wrapping_mul(33).wrapping_add(v));
    let mut calls = Vec::new();
    let mut chunks = Vec::new();
    let mut split = slice.split_inclusive(|item| {
        let id = item[0];
        assert_eq!(item[1],id ^ 90);
        let i = calls.len() as u64;
        calls.push(id);
        fold(id+1);
        match a[6] { 0=>false, 1=>true, 2=>id%3==1, _=>(id+i)&3==0 }
    });
    for i in 0..a[7] {
        let (lo,hi) = split.size_hint();
        fold(lo as u64);
        fold(hi.unwrap() as u64);
        let back = (a[5]&1) ^ ((a[5]>>1)&i&1);
        let part = if back == 0 { split.next() } else { split.next_back() };
        let Some(part) = part else { break };
        let offset = (part.as_ptr() as usize - data.as_ptr() as usize) / std::mem::size_of::<Box<[u64;2]>>();
        chunks.push(format!("{offset},{}",part.len()));
        fold(999+part.len() as u64);
        for item in part { fold(item[0]+1); }
    }
    println!("1 {}",hash.get());
    println!("{}",calls.iter().map(u64::to_string).collect::<Vec<_>>().join(" "));
    println!("{}",chunks.join(" "));
}

fn main() {
    for line in io::stdin().lock().lines() {
        run(&line.unwrap().split_whitespace().map(|s|s.parse().unwrap()).collect::<Vec<u64>>());
    }
}
