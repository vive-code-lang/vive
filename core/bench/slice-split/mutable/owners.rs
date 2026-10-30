use std::cell::RefCell;
use std::io::{self, BufRead};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::rc::Rc;

type Releases = Rc<RefCell<Vec<(u64, u64)>>>;
struct Ticket { ordinal: u64, tag: Box<u64>, releases: Releases }
impl Drop for Ticket {
    fn drop(&mut self) { self.releases.borrow_mut().push((self.ordinal, *self.tag)); }
}

fn compare(args: &[u64]) -> (u64, u64, u64, Vec<(u64,u64)>) {
    let [n, kind, back, limit, pf, vf, deny] = *<&[u64; 7]>::try_from(args).unwrap();
    let releases = Releases::default();
    let mut attempts = 0;
    let mut allocate = || {
        let id = attempts;
        attempts += 1;
        (id != deny).then_some(id)
    };
    let ticket = |id, tag| Ticket { ordinal: id, tag: Box::new(tag), releases: releases.clone() };
    let mut words = Vec::with_capacity(n as usize);
    let result = (|| {
        if n > 0 { allocate()?; }
        for i in 0..n { words.push(ticket(allocate()?, i & 1)); }
        let mut spare = ticket(allocate()?, 3);
        let mut gate = ticket(allocate()?, 7);
        let mut calls = 0;
        let mut entries = 0;
        let pred = |item: &Ticket| {
            calls += 1;
            *gate.tag = calls;
            if calls == pf { panic!("predicate refused"); }
            *item.tag & 1 != 0
        };
        let mut visit = |part: &mut [Ticket]| {
            entries += 1;
            part.reverse();
            if let Some(first) = part.first_mut() { std::mem::swap(first, &mut spare); }
            entries != vf
        };
        let mut code = 0;
        macro_rules! double {
            ($it:expr) => {{
                let mut iter = $it;
                for step in 0..2 {
                    let accepted = catch_unwind(AssertUnwindSafe(|| {
                        let part = if back ^ step == 0 { iter.next() } else { iter.next_back() };
                        part.is_some_and(&mut visit)
                    })).unwrap_or(false);
                    code = (code << 1) + u64::from(accepted);
                }
            }};
        }
        macro_rules! bounded {
            ($it:expr) => {{
                let mut iter = $it;
                for _ in 0..2 {
                    let accepted = catch_unwind(AssertUnwindSafe(|| iter.next().is_some_and(&mut visit)))
                        .unwrap_or(false);
                    code = (code << 1) + u64::from(accepted);
                }
            }};
        }
        match kind {
            0 => double!(words.split_mut(pred)),
            1 => double!(words.rsplit_mut(pred)),
            2 => double!(words.split_inclusive_mut(pred)),
            3 => bounded!(words.splitn_mut(limit as usize, pred)),
            4 => bounded!(words.rsplitn_mut(limit as usize, pred)),
            5..=7 => {
                let edge = if kind == 5 || back == 0 { 0 } else { n as usize / 4 };
                let selected = &mut words[edge..n as usize-edge];
                let mut iter = selected.chunk_by_mut(|left, right| {
                    calls += 1;
                    *gate.tag = calls;
                    if calls == pf { panic!("predicate refused"); }
                    left.tag <= right.tag
                });
                if kind == 5 {
                    double!(iter);
                } else {
                    code = u64::from(catch_unwind(AssertUnwindSafe(|| loop {
                        let part = if kind == 6 { iter.next() } else { iter.next_back() };
                        match part {
                            None => return true,
                            Some(group) => { if !visit(group) { return false; } }
                        }
                    })).unwrap_or(false));
                }
            }
            8..=12 => {
                let mut rest = &mut words[..];
                let mut lo = 0usize;
                for op in [kind, if back == 0 { 11 } else { 12 }] {
                    let at = limit as usize;
                    let part = match op {
                        8 => rest.split_off_mut(..at),
                        9 => rest.split_off_mut(..=at),
                        10 => rest.split_off_mut(at..),
                        11 => rest.split_off_first_mut().map(std::slice::from_mut),
                        _ => rest.split_off_last_mut().map(std::slice::from_mut),
                    };
                    let ok = part.is_some_and(|group| {
                        if matches!(op, 8 | 9 | 11) { lo += group.len(); }
                        visit(group)
                    });
                    code = (code << 1) | u64::from(ok);
                }
                code |= ((lo as u64) << 40) | (((lo + rest.len()) as u64) << 16);
            }
            _ => unreachable!(),
        }
        drop(spare);
        drop(gate);
        Some((calls << 4) + (entries << 2) + code)
    })();
    while let Some(word) = words.pop() { drop(word); }
    let released = releases.take();
    (u64::from(result.is_some()), result.unwrap_or(0), attempts, released)
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for row in io::stdin().lock().lines() {
        let args: Vec<u64> = row.unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        let (ok, result, attempts, releases) = compare(&args);
        print!("{ok} {result} {attempts}");
        for (id, tag) in releases { print!(" {id}:{tag}"); }
        println!();
    }
}
