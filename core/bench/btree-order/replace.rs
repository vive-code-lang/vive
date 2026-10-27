use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, BufRead};

thread_local! { static RELEASED: RefCell<Vec<u64>> = const { RefCell::new(Vec::new()) }; }

struct Job { rank: u64, payload: Box<u64> }

impl PartialEq for Job { fn eq(&self, other: &Self) -> bool { self.rank == other.rank } }
impl Eq for Job {}
impl PartialOrd for Job { fn partial_cmp(&self, other: &Self) -> Option<Ordering> { Some(self.cmp(other)) } }
impl Ord for Job { fn cmp(&self, other: &Self) -> Ordering { self.rank.cmp(&other.rank) } }
impl Drop for Job {
    fn drop(&mut self) { RELEASED.with_borrow_mut(|tags| tags.push(*self.payload)); }
}

fn mix(h: &mut u64, x: u64) { *h = h.wrapping_mul(33).wrapping_add(x); }
fn finish(h: &mut u64, job: Job) { mix(h, job.rank); mix(h, *job.payload); }

fn map_key(rank: u64, query: u64, payload: u64) -> u64 {
    let job = |rank, tag| Job { rank, payload: Box::new(tag) };
    let mut map = BTreeMap::new();
    map.insert(job(rank, 101), job(rank ^ 93, payload));
    let mut h = 7;
    let candidate = job(query, 202);
    if let Some((old, value)) = map.remove_entry(&candidate) {
        let address = std::ptr::from_ref(value.payload.as_ref());
        map.insert(candidate, value);
        assert_eq!(address, std::ptr::from_ref(map.values().next().unwrap().payload.as_ref()));
        mix(&mut h, 1);
        finish(&mut h, old);
    } else {
        mix(&mut h, 0);
        finish(&mut h, candidate);
    }
    for (key, value) in map { finish(&mut h, key); finish(&mut h, value); }
    h
}

fn print_history(h: u64) {
    print!("{h}");
    RELEASED.with_borrow_mut(|tags| { for tag in tags.drain(..) { print!(" {tag}"); } });
    println!();
}

fn main() {
    let map_mode = std::env::args().nth(1).as_deref() == Some("map");
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let args: Vec<u64> = line.split_whitespace().map(|x| x.parse().unwrap()).collect();
        let [n, q, rounds, reverse]: [u64; 4] = args.try_into().unwrap();
        if map_mode { print_history(map_key(n, q, rounds)); continue; }
        let mut set = BTreeSet::new();
        for i in 0..n {
            let rank = if reverse & 1 == 0 { i } else { n - 1 - i };
            assert!(set.insert(Job { rank, payload: Box::new(rank + 100) }));
        }
        let mut h = 7;
        for i in 0..rounds {
            let displaced = set.replace(Job { rank: q, payload: Box::new(9000 + i) });
            if reverse >= 2 && displaced.is_some() {
                let member = set.pop_first().unwrap();
                assert!(set.insert(member));
            }
            match displaced {
                None => mix(&mut h, 0),
                Some(old) => { mix(&mut h, 1); finish(&mut h, old); }
            }
        }
        for old in set { finish(&mut h, old); }
        print_history(h);
    }
}
