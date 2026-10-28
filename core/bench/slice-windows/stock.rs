use std::io::{self,BufRead};

fn fold(mut h: u64, items: &[[u64;2]]) -> u64 {
    h = h.wrapping_mul(33).wrapping_add(items.len() as u64);
    for item in items {
        for v in item { h = h.wrapping_mul(33).wrapping_add(*v); }
    }
    h
}

fn trace([n,first,length,width,pattern]: [u64;5]) -> Option<u64> {
    let items: Vec<_> = (0..n).map(|i| [i,i^90]).collect();
    let src = items.get(first as usize..first.checked_add(length)? as usize)?;
    if width == 0 { return None; }
    let mut it = src.windows(width as usize);
    let mut h=7u64;
    if let Some(held) = it.next() {
        if let Some(w) = it.next_back() { h=fold(h,w); }
        h=fold(h,held);
        let mut bits=pattern;
        loop {
            h=h.wrapping_mul(33).wrapping_add(it.len() as u64);
            let w=if bits&1==0 { it.next() } else { it.next_back() };
            bits >>= 1;
            match w {Some(s)=>h=fold(h,s), None=>break}
        }
    }
    assert!(it.next_back().is_none());
    Some(h)
}

fn main() {
    for line in io::stdin().lock().lines() {
        let values:Vec<u64>=line.unwrap().split_whitespace().map(|v|v.parse().unwrap()).collect();
        match trace(values.try_into().unwrap()) {
            Some(h)=>println!("1 {h}"),
            None=>println!("0 0"),
        }
    }
}
