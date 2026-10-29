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
    println!("{histories} Rust/Vive child-sort histories; two cross-thread owning paths");
}
