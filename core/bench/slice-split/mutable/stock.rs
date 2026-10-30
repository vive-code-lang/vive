use std::io::{self, BufRead};
use std::panic::{catch_unwind, AssertUnwindSafe};

fn walk(steps: usize, frame: &mut [u64], mut visit: impl FnMut(usize) -> bool) {
    for (step, event) in frame[..steps].iter_mut().enumerate() {
        *event = u64::from(catch_unwind(AssertUnwindSafe(|| visit(step))).unwrap_or(false));
    }
}

fn run(args: &[u64]) -> (u64, u64, usize, Vec<u64>) {
    let [n, mask, kind, limit, pattern, steps, pred_fail, visit_fail, stateful, deny] =
        *<&[u64; 10]>::try_from(args).unwrap();
    let (n, steps) = (n as usize, steps as usize);
    let pred_cap = n * (steps + 1);
    let visit_cap = (n + 1) * steps;
    let mut frame = vec![0; 3 + steps + n + pred_cap + visit_cap];
    let allocations = [n, pred_cap, visit_cap].into_iter().filter(|&s| s != 0).count();
    if (deny as usize) < allocations {
        return (0, 0, deny as usize + 1, frame);
    }

    let mut words: Vec<u64> = (1..=n as u64).collect();
    let mut probes = Vec::new();
    let mut marks = Vec::new();
    let mut entries = 0u64;
    let pred = |word: &u64| {
        probes.push(*word);
        let calls = probes.len() as u64;
        if calls == pred_fail { panic!("predicate refused"); }
        let shift = (word - 1 + if stateful == 0 { 0 } else { calls }) & 7;
        (mask >> shift) & 1 != 0
    };
    let mut edit = |part: &mut [u64]| {
        entries += 1;
        marks.push(part.len() as u64);
        for word in part {
            marks.push(*word);
            *word += entries;
            if entries == visit_fail { return false; }
        }
        entries != visit_fail
    };

    macro_rules! double {
        ($receiver:expr) => {{
            let mut iter = $receiver;
            walk(steps, &mut frame[3..], |step| {
                let piece = if (pattern >> step) & 1 == 0 { iter.next() } else { iter.next_back() };
                piece.is_some_and(&mut edit)
            });
        }};
    }
    macro_rules! bounded {
        ($receiver:expr) => {{
            let mut iter = $receiver;
            walk(steps, &mut frame[3..], |_| iter.next().is_some_and(&mut edit));
        }};
    }
    let mut edge_bounds = 0u64;
    match kind {
        0 => double!(words.split_mut(pred)),
        1 => double!(words.rsplit_mut(pred)),
        2 => double!(words.split_inclusive_mut(pred)),
        3 => bounded!(words.splitn_mut(limit as usize, pred)),
        4 => bounded!(words.rsplitn_mut(limit as usize, pred)),
        5..=7 => {
            let selected = if kind == 5 { &mut words[..] } else { &mut words[limit as usize..pattern as usize] };
            let mut iter = selected.chunk_by_mut(|left, right| {
                probes.push((left << 32) | right);
                let calls = probes.len() as u64;
                if calls == pred_fail { panic!("predicate refused"); }
                let shift = (left * 3 + right + if stateful == 0 { 0 } else { calls }) & 7;
                (mask >> shift) & 1 != 0
            });
            if kind == 5 {
                for (step, event) in frame[3..3+steps].iter_mut().enumerate() {
                    let (low, high) = iter.size_hint();
                    let visited = catch_unwind(AssertUnwindSafe(|| {
                        let part = if (pattern >> step) & 1 == 0 { iter.next() } else { iter.next_back() };
                        part.is_some_and(&mut edit)
                    })).unwrap_or(false);
                    *event = ((low as u64) << 32) | ((high.unwrap() as u64) << 1) | u64::from(visited);
                }
            } else {
                frame[3] = u64::from(catch_unwind(AssertUnwindSafe(|| loop {
                    let part = if kind == 6 { iter.next() } else { iter.next_back() };
                    match part {
                        None => return true,
                        Some(group) => { if !edit(group) { return false; } }
                    }
                })).unwrap_or(false));
            }
        }
        8 => {
            let first = (mask & 15) as usize;
            let end = n.wrapping_sub(((mask >> 4) & 15) as usize);
            if let Some(window) = words.get_mut(first..end) {
                let mut rest = window;
                let mut lo = first;
                for (step, event) in frame[3..3+steps].iter_mut().enumerate() {
                    let op = (pattern >> (3*step)) & 7;
                    let at = limit.wrapping_add(if stateful == 0 { 0 } else { step as u64 }) as usize;
                    let taken = match op {
                        0 => rest.split_off_mut(..at),
                        1 => rest.split_off_mut(..=at),
                        2 => rest.split_off_mut(at..),
                        3 => rest.split_off_first_mut().map(std::slice::from_mut),
                        _ => rest.split_off_last_mut().map(std::slice::from_mut),
                    };
                    let accepted = taken.is_some_and(|group| {
                        if matches!(op, 0 | 1 | 3) { lo += group.len(); }
                        edit(group)
                    });
                    *event = ((rest.len() as u64) << 1) | u64::from(accepted);
                }
                edge_bounds = ((lo as u64) << 32) | (lo + rest.len()) as u64;
            } else {
                edge_bounds = u64::MAX;
            }
        }
        _ => unreachable!(),
    }
    frame[0] = probes.len() as u64;
    frame[1] = entries;
    frame[2] = marks.len() as u64;
    let values = 3 + steps;
    frame[values..values+n].copy_from_slice(&words);
    let seen = values + n;
    frame[seen..seen+probes.len()].copy_from_slice(&probes);
    let visited = seen + pred_cap;
    frame[visited..visited+marks.len()].copy_from_slice(&marks);
    (1, (entries + probes.len() as u64).wrapping_add(edge_bounds), allocations, frame)
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for row in io::stdin().lock().lines() {
        let args: Vec<u64> = row.unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        let (ok, result, allocations, frame) = run(&args);
        print!("{ok} {result} {allocations}");
        for word in frame { print!(" {word}"); }
        println!();
    }
}
