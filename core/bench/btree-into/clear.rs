use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, BufRead};

thread_local! {
    static DROPS: RefCell<Vec<u64>> = const { RefCell::new(Vec::new()) };
}

struct Payload(Box<[u64; 2]>);

impl Drop for Payload {
    fn drop(&mut self) {
        DROPS.with_borrow_mut(|items| items.push(self.0[0]));
    }
}

fn mix(h: u64, word: u64) -> u64 {
    h.wrapping_mul(33).wrapping_add(word)
}

fn drain(mut keys: impl DoubleEndedIterator<Item = u64>, pattern: u64, mut h: u64) -> u64 {
    let mut step = 0;
    loop {
        let forward = (pattern - 1) >> (step % 64) & 1 == 0;
        let key = if forward { keys.next() } else { keys.next_back() };
        let Some(key) = key else { break };
        h = mix(h, key);
        step += 1;
    }
    h
}

fn history([n, order, prune, pattern, refill, rounds]: [u64; 6]) -> u64 {
    let mut map = BTreeMap::new();
    let mut set = BTreeSet::new();
    let key = |i| if i + 1 == n { u64::MAX } else { 3 * i };
    for i in 0..n {
        let rank = if order == 0 { i } else if i % 2 == 0 { i / 2 } else { n - 1 - i / 2 };
        let k = key(rank);
        map.insert(k, Payload(Box::new([k, k ^ 90])));
        set.insert(k);
    }
    if prune != 0 {
        for i in (1..n).step_by(3) {
            map.remove(&key(i)).unwrap();
            assert!(set.remove(&key(i)));
        }
        for i in (1..n).step_by(6) {
            let k = 3 * i + 1;
            map.insert(k, Payload(Box::new([k, k ^ 90])));
            set.insert(k);
        }
    }
    let (mut h, mut sh) = (7, 7);
    for r in 0..=rounds {
        h = mix(h, map.len() as u64);
        sh = mix(sh, set.len() as u64);
        if r == rounds {
            let answer = drain(map.into_keys(), 1, h);
            assert_eq!(answer, drain(set.into_iter(), 1, sh));
            return answer;
        }
        if pattern == 0 || pattern == 3 {
            map.clear();
            set.clear();
        } else {
            h = drain(std::mem::take(&mut map).into_keys(), pattern, h);
            sh = drain(std::mem::take(&mut set).into_iter(), pattern, sh);
        }
        assert!(map.is_empty() && set.is_empty());
        for i in 0..refill {
            let k = r * 65537 + refill - i;
            assert!(map.insert(k, Payload(Box::new([k, k ^ 90]))).is_none());
            assert!(set.insert(k));
        }
    }
    unreachable!()
}

fn first_after_clear(key: u64, mode: u64) -> u64 {
    use std::ops::Bound::{Excluded, Unbounded};
    let mut map = BTreeMap::from([(1u64, 7u64)]);
    map.clear();
    assert!(map.is_empty() && !map.contains_key(&key));
    assert!(map.iter().next().is_none() && map.iter().next_back().is_none());
    assert!(map.range((Excluded(key), Unbounded)).next().is_none());
    assert!(map.range((Unbounded, Excluded(key))).next_back().is_none());
    assert!(map.range((Excluded(key), Excluded(key))).next().is_none());
    let value = key ^ 23;
    if mode & 1 == 0 { assert!(map.insert(key, value).is_none()); }
    else { *map.entry(key).or_default() = value; }
    let (stored, moved) = map.remove_entry(&key).unwrap();
    mix(stored, moved)
}

fn main() {
    let mode = std::env::args().nth(1);
    let events = mode.as_deref() == Some("events");
    for line in io::stdin().lock().lines() {
        let words: Vec<_> = line.unwrap().split_whitespace().map(|x| x.parse().unwrap()).collect();
        if mode.as_deref() == Some("first") {
            println!("{}", first_after_clear(words[0], words[1]));
            continue;
        }
        let result = history(words.try_into().unwrap());
        print!("{result}");
        DROPS.with_borrow_mut(|dropped| {
            if events {
                for k in dropped.iter() { print!(" {k}"); }
            }
            dropped.clear();
        });
        println!();
    }
}
