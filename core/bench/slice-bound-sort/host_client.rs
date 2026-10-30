#![allow(dead_code, non_snake_case)]

mod api { include!(env!("VIVE_HOST_OWNED_API")); }
use api::{Call, Words};

fn accepted<O, E, I>(call: Call<O, E, I>) -> O {
    match call {
        Call::Success(value) => value,
        _ => panic!("unexpected owning call outcome"),
    }
}

fn input(n: usize) -> Vec<u64> {
    (0..n).map(|i| match i % 5 {
        0 => u64::MAX,
        1 => 0,
        2 => 17,
        _ => (i as u64).wrapping_mul(0x9e3779b97f4a7c15).rotate_left(27),
    }).collect()
}

fn loaded(expected: &[u64], reserve: u64) -> Words {
    let (capacity, mut words) = accepted(Words::create(reserve));
    assert_eq!(capacity, reserve);
    for &item in expected {
        accepted(words.push(item));
    }
    words
}

fn drain(mut words: Words, expected: &[u64]) {
    for &item in expected.iter().rev() {
        assert_eq!(accepted(words.pop()), (item,));
    }
    assert!(matches!(words.pop(), Call::Refused(())));
}

fn compare(mut words: Words, mut expected: Vec<u64>, cut: usize, side: u64, reverse: u64) {
    let args = (cut as u64, side, reverse);
    let response = words.sort_child(args.0, args.1, args.2);
    if cut > expected.len() {
        assert!(matches!(response, Call::Refused(x) if x == args));
    } else {
        assert_eq!(accepted(response), args);
        let (left, right) = expected.split_at_mut(cut);
        let selected = if side == 0 { left } else { right };
        selected.sort_unstable_by(|a, b| if reverse == 0 { a.cmp(b) } else { b.cmp(a) });
    }
    drain(words, &expected);
}

fn select(expected: &[u64], cut: usize, side: u64, reverse: u64, rank: usize) {
    let mut words = loaded(expected, expected.len() as u64);
    let args = (cut as u64, side, reverse, rank as u64);
    let response = words.select_child(args.0, args.1, args.2, args.3);
    let (start, end) = if side == 0 { (0, cut) } else { (cut, expected.len()) };
    if cut > expected.len() || rank >= end - start {
        assert!(matches!(response, Call::Refused(x) if x == args));
        drain(words, expected);
        return;
    }
    assert_eq!(accepted(response), args);
    let mut found: Vec<_> = (0..expected.len()).map(|_| accepted(words.pop()).0).collect();
    found.reverse();
    assert!(matches!(words.pop(), Call::Refused(())));
    assert_eq!(&found[..start], &expected[..start]);
    assert_eq!(&found[end..], &expected[end..]);
    let selected = &found[start..end];
    let mut stock = expected[start..end].to_vec();
    let compare = |a: &u64, b: &u64| if reverse == 0 { a.cmp(b) } else { b.cmp(a) };
    let (_, pivot, _) = stock.select_nth_unstable_by(rank, compare);
    assert_eq!(selected[rank], *pivot);
    assert!(selected[..rank].iter().all(|x| compare(x, pivot).is_le()));
    assert!(selected[rank+1..].iter().all(|x| compare(x, pivot).is_ge()));
    stock.sort_unstable();
    let mut members = selected.to_vec();
    members.sort_unstable();
    assert_eq!(members, stock);
}

fn selection_cases() -> usize {
    let mut count = 0;
    for n in [0, 1, 2, 15, 16, 17, 31, 65, 129, 257, 1025] {
        let saw: Vec<_> = (0..n).map(|i| ((i*31+17)%23) as u64).collect();
        let organ: Vec<_> = (0..n).map(|i| i.min(n-i) as u64).collect();
        let monotone: Vec<_> = (0..n as u64).collect();
        for values in [input(n), saw, organ, monotone, vec![u64::MAX; n]] {
            let mut cuts = vec![0, n/2, n, n+1];
            cuts.dedup();
            for cut in cuts {
                for side in [0, 1] {
                    let length = if cut > n { 0 } else if side == 0 { cut } else { n-cut };
                    let mut ranks = vec![0, length/4, length/2, length.saturating_sub(1), length];
                    ranks.dedup();
                    for rank in ranks {
                        for reverse in [0, 1] {
                            select(&values, cut, side, reverse, rank);
                            count += 1;
                        }
                    }
                }
            }
        }
    }
    count
}

fn stable_cases(cached: bool) -> usize {
    let mut count = 0;
    for n in [0, 1, 2, 7, 16, 17, 33, 129, 4096] {
        for shape in 0..5 {
            let tagged: Vec<_> = (0..n).map(|i| {
                let rank = match shape {
                    0 => i % 11,
                    1 => (n-i) / 3,
                    2 => i.min(n-i) / 2,
                    3 => (i*11939+17) % 23,
                    _ => 1,
                };
                ((rank as u64) << 32) | i as u64
            }).collect();
            let mut cuts = vec![0, 1, n/2, n, n+1];
            cuts.sort_unstable();
            cuts.dedup();
            for cut in cuts {
                for side in [0, 1] {
                    for reverse in [0, 1] {
                        let mut words = loaded(&tagged, n as u64);
                        let result = if cached { words.cached_child(cut as u64, side, reverse) }
                                     else { words.stable_child(cut as u64, side, reverse) };
                        let mut expected = tagged.clone();
                        if cut > n {
                            assert!(matches!(result, Call::Refused((c,s,r)) if (c,s,r)==(cut as u64,side,reverse)));
                        } else {
                            accepted(result);
                            let (left, right) = expected.split_at_mut(cut);
                            let child = if side == 0 { left } else { right };
                            if cached {
                                child.sort_by_cached_key(|item| {
                                    let rank = item >> 32;
                                    if reverse == 0 { rank } else { !rank }
                                });
                            } else {
                                child.sort_by(|a,b| {
                                    let order = (a >> 32).cmp(&(b >> 32));
                                    if reverse == 0 { order } else { order.reverse() }
                                });
                            }
                        }
                        drain(words, &expected);
                        count += 1;
                    }
                }
            }
        }
    }
    count
}

fn main() {
    let mut histories = 0;
    for n in [0, 1, 2, 15, 16, 17, 97, 257, 4096] {
        let values = input(n);
        let mut cuts = vec![0, 1, n / 2, n, n + 1];
        cuts.sort_unstable();
        cuts.dedup();
        for cut in cuts {
            for side in [0, 1] {
                for reverse in [0, 1] {
                    for reserve in [0, n as u64 + 3] {
                        compare(loaded(&values, reserve), values.clone(), cut, side, reverse);
                        histories += 1;
                    }
                }
            }
        }
    }
    // Exercise the actual thread-neutral native provider and the owning Drop on the worker.
    let values = input(1025);
    let mut words = loaded(&values, 0);
    assert!(matches!(words.sort_child(u64::MAX, 0, 0), Call::Refused((u64::MAX, 0, 0))));
    std::thread::spawn(move || compare(words, values, 195, 1, 1)).join().unwrap();
    // Leave populated storage to the generated wrapper's Drop on another thread.
    let words = loaded(&input(65), 0);
    std::thread::spawn(move || drop(words)).join().unwrap();
    let selections = selection_cases();
    let stable = stable_cases(false);
    let cached = stable_cases(true);
    println!("{histories} Rust/Vive child-sort histories; {selections} rank selections; {stable} stable sorts; {cached} cached-key sorts; two cross-thread owning paths");
}
