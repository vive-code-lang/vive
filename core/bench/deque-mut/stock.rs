use std::collections::VecDeque;
use std::io::{self, BufRead};
use std::panic::{catch_unwind, AssertUnwindSafe};

fn history(n: u64, layout: u64, first: u64, end: u64, mut tape: u64) -> Vec<u64> {
    let mut deque = VecDeque::with_capacity(n as usize);
    for tag in 1..=n {
        let resident = Box::new(tag);
        if layout == 1 && tag % 2 == 0 { deque.push_front(resident) } else { deque.push_back(resident) }
    }
    if layout == 2 && n > 0 {
        let front = deque.pop_front().unwrap();
        deque.push_back(front);
    }
    let original: Vec<_> = deque.iter().map(|v| (&**v as *const u64, **v)).collect();
    let mut replaced = Vec::new();
    let mut events = Vec::new();
    if first != u64::MAX && (first > end || end > n) {
        assert!(catch_unwind(AssertUnwindSafe(|| { deque.range_mut(first as usize..end as usize); })).is_err());
        events.push(3 << 16);
    } else {
        let mut iter = if first == u64::MAX { deque.iter_mut() } else { deque.range_mut(first as usize..end as usize) };
        let mut remaining = iter.len();
        while tape & 15 != 0 {
            let op = tape & 15;
            tape >>= 4;
            let item = if op % 2 == 1 { iter.next() } else { iter.next_back() };
            let Some(item) = item else {
                assert_eq!(remaining, 0);
                assert!(iter.next().is_none() && iter.next_back().is_none());
                break;
            };
            let old = **item;
            let changed = old + 256 + events.len() as u64;
            if op <= 2 {
                **item = changed;
            } else {
                replaced.push(old);
                *item = Box::new(changed);
            }
            events.push((1 << 16) | old);
            remaining -= 1;
            assert_eq!(iter.len(), remaining);
        }
        events.push((2 << 16) | remaining as u64);
    }
    for ((address, tag), resident) in original.into_iter().zip(deque) {
        assert_eq!(address == &*resident, !replaced.contains(&tag));
        events.push((4 << 16) | *resident);
    }
    events
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let fields: Vec<u64> = line.unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        let [n, layout, first, end, tape] = fields[..] else { panic!("expected deque history") };
        let image = history(n, layout, first, end, tape);
        println!("{}", image.iter().map(u64::to_string).collect::<Vec<_>>().join(" "));
    }
}
