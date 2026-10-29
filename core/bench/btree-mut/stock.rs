use std::collections::BTreeMap;
use std::io::{self, BufRead};
use std::ops::Bound::{Excluded, Included, Unbounded};
use std::panic::{catch_unwind, AssertUnwindSafe};

fn visit<'a>(iter: impl DoubleEndedIterator<Item = &'a mut Box<u64>>, mask: u64, limit: u64, replace: bool) -> Vec<u64> {
    let mut iter = iter;
    let mut visits = Vec::new();
    for i in 0..limit {
        let item = if mask.rotate_right(i as u32) & 1 == 0 { iter.next() } else { iter.next_back() };
        let Some(value) = item else {
            assert!(iter.next().is_none() && iter.next_back().is_none());
            break;
        };
        visits.push(**value);
        if replace { *value = Box::new(**value); }
        else { **value = value.wrapping_add(i).wrapping_add(71); }
    }
    visits
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let args: Vec<u64> = line.unwrap().split_whitespace().map(|n| n.parse().unwrap()).collect();
        let [n, mode, prune, lo, hi, flags, mask, limit, api] = args[..] else { panic!("case") };
        let key = |i| if i+1 == n { u64::MAX } else { 3*i };
        let mut map = BTreeMap::new();
        for i in 0..n {
            let rank = if mode == 0 { i } else if i % 2 == 0 { i/2 } else { n-1-i/2 };
            map.insert(key(rank), Box::new(key(rank)));
        }
        if prune != 0 {
            for i in (1..n).step_by(3) { map.remove(&key(i)); }
            for i in (1..n).step_by(6) { map.insert(3*i+1, Box::new(3*i+1)); }
        }
        let bound = |key, present, strict| if flags & present == 0 { Unbounded }
            else if flags & strict != 0 { Excluded(key) } else { Included(key) };
        let trace = catch_unwind(AssertUnwindSafe(|| match api {
            0 | 5 => visit(map.range_mut((bound(lo,1,4), bound(hi,2,8))).map(|(k,v)| { assert_eq!(*k, **v); v }),mask,limit,api >= 3),
            1 | 3 => visit(map.iter_mut().map(|(k,v)| { assert_eq!(*k, **v); v }),mask,limit,api >= 3),
            _ => visit(map.values_mut(),mask,limit,api >= 3),
        }));
        let mut image = vec![0; 3+3*n as usize];
        image[0] = u64::from(trace.is_ok());
        let visits = trace.unwrap_or_default();
        image[1] = visits.len() as u64;
        image[2] = map.len() as u64;
        image[3..3+visits.len()].copy_from_slice(&visits);
        let mut offset = 3+n as usize;
        for (k,v) in map {
            image[offset] = k;
            image[offset+1] = *v;
            offset += 2;
        }
        println!("{}", image.iter().map(u64::to_string).collect::<Vec<_>>().join(" "));
    }
}
