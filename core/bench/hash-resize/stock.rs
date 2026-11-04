use std::collections::{HashMap, HashSet};
use std::io::{self, BufRead};

macro_rules! trace {
    ($table:expr, $put:expr, $has:expr, $n:expr, $holes:expr, $mode:expr, $bound:expr) => {{
        let mut t = $table;
        for i in 0..$n { ($put)(&mut t, i); }
        if $holes != 0 {
            for i in (0..$n).step_by(if $holes == 1 { 2 } else { 1 }) { t.remove(&i); }
        }
        let before = t.capacity();
        let bound = $bound as usize;
        let accepted = match $mode {
            0 => t.try_reserve(bound).is_ok(),
            1 => { t.shrink_to(bound); true },
            _ => { t.shrink_to_fit(); true },
        };
        let cap = t.capacity();
        let valid = if !accepted { cap == before }
            else if $mode == 0 { cap >= t.len().checked_add(bound).unwrap() }
            else if $mode == 2 { cap >= t.len() }
            // Rehashing can recover tombstones and raise reported usable
            // capacity even when the backing allocation shrinks.
            else { cap >= bound.min(before).max(t.len()) };
        let mut h = [accepted as u64, valid as u64, t.len() as u64].into_iter()
            .fold(7u64, |h, x| h.wrapping_mul(33).wrapping_add(x));
        for i in 0..=$n { h = h.wrapping_mul(33).wrapping_add(($has)(&t, &i) as u64); }
        h
    }};
}

fn main() {
    for row in io::stdin().lock().lines() {
        let row: Vec<u64> = row.unwrap().split_whitespace().map(|v| v.parse().unwrap()).collect();
        let [family, r, n, holes, mode, bound] = row[..] else { unreachable!() };
        let h = if family == 0 {
            trace!(HashMap::<u64,u64>::with_capacity(r as usize), |m: &mut HashMap<u64,u64>, i| m.insert(i,i^90),
                   HashMap::contains_key,n,holes,mode,bound)
        } else {
            trace!(HashSet::<u64>::with_capacity(r as usize), HashSet::insert, HashSet::contains,n,holes,mode,bound)
        };
        println!("{h}");
    }
}
