#![forbid(unsafe_code)]
use std::io::{self, BufRead};

type Element = Box<[u64; 2]>;

fn walk<'a>(mut iter: impl DoubleEndedIterator<Item = &'a [Element]>, order: u64,
            stop: usize, mut emit: impl FnMut(&'a [Element])) {
    for i in 0..stop {
        let back = match order { 1 => true, 2 => i & 1 == 1, 3 => i & 1 == 0, _ => false };
        let part = if back { iter.next_back() } else { iter.next() };
        let Some(part) = part else { break };
        emit(part);
    }
}

fn main() {
    for line in io::stdin().lock().lines() {
        let v: Vec<u64> = line.unwrap().split_whitespace().map(|w| w.parse().unwrap()).collect();
        let [n, first, amount, key, shape, kind, limit, order, stop] = v[..] else { unreachable!() };
        let data: Vec<Element> = (0..n).map(|i| {
            let tag = match shape { 0 => i, 1 => i & 3, 2 => 0, _ => (i >> 1) & 3 };
            Box::new([tag, tag ^ 90])
        }).collect();
        let needle = Box::new([key, key ^ 90]);
        let Some(src) = first.checked_add(amount).and_then(|end| data.get(first as usize..end as usize))
            else { println!("0 0||"); continue };
        let offset = |p: *const Element| (p as usize - data.as_ptr() as usize) / std::mem::size_of::<Element>();
        let mut h = 7u64;
        let mut probes = Vec::new();
        let mut chunks = Vec::new();
        let equal = |x: &Element| {
            probes.push(offset(x));
            x == &needle
        };
        let emit = |part: &[Element]| {
            chunks.push((offset(part.as_ptr()), part.len()));
            h = h.wrapping_mul(33).wrapping_add(999 + part.len() as u64);
            for x in part { h = h.wrapping_mul(33).wrapping_add(x[0]); }
        };
        match kind {
            0 => walk(src.split(equal), order, stop as usize, emit),
            1 => walk(src.rsplit(equal), order, stop as usize, emit),
            2 => src.splitn(limit as usize, equal).take(stop as usize).for_each(emit),
            _ => src.rsplitn(limit as usize, equal).take(stop as usize).for_each(emit),
        }
        print!("1 {h}|");
        for (i, p) in probes.iter().enumerate() { print!("{}{p}", if i == 0 { "" } else { " " }); }
        print!("|");
        for (i, (off, len)) in chunks.iter().enumerate() {
            print!("{}{off},{len}", if i == 0 { "" } else { " " });
        }
        println!();
    }
}
