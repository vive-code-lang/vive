use std::collections::HashMap;
use std::io::{self, BufRead};
use std::panic::{self, AssertUnwindSafe};

fn key(rank: u64) -> u64 {
    rank.wrapping_mul(41).wrapping_sub(1)
}

fn history<const N: usize>(n: u64, reverse: u64, code: u64, mode: u64) -> Vec<u64> {
    let mut map = HashMap::with_capacity(n as usize);
    for i in 0..n {
        let rank = if reverse == 0 { i } else { n - i - 1 };
        let tag = 700 + rank;
        map.insert(key(rank), Box::new([tag, tag ^ 90]));
    }
    let keys = std::array::from_fn::<_, N, _>(|i| key((code >> (4 * i)) & 15));
    let mut image = vec![0; 3 + N + n as usize];
    // Rust panics on repeated hits before exposing any mutable reference.
    let opened = panic::catch_unwind(AssertUnwindSafe(|| {
        let mut found = map.get_disjoint_mut(keys.each_ref());
        let hits = found.iter().flatten().count();
        image[0] = 1;
        // Vive's explicit close also tests a missing or displaced return.
        image[1] = u64::from(hits > 0 && (mode == 4 || (mode == 5 && hits < N)));
        image[2] = hits as u64;
        for (i, entry) in found.iter_mut().enumerate() {
            if let Some(item) = entry {
                let tag = item[0];
                image[3 + i] = tag;
                if mode == 1 {
                    let changed = tag + i as u64 + 17;
                    ***item = [changed, changed ^ 90];
                } else if mode == 3 {
                    **item = Box::new([tag, tag ^ 90]);
                }
            }
        }
        if mode == 2 && N >= 2 {
            let (lhs, rhs) = found.split_at_mut(1);
            if let (Some(a), Some(b)) = (&mut lhs[0], &mut rhs[0]) {
                std::mem::swap(*a, *b);
            }
        }
    }));
    if opened.is_err() {
        assert_eq!(image[0], 0);
    }
    for rank in 0..n {
        let item = map.remove(&key(rank)).unwrap();
        assert_eq!(item[1], item[0] ^ 90);
        image[3 + N + rank as usize] = item[0];
    }
    image
}

fn main() {
    panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let args: Vec<u64> = line.unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        let [n, reverse, width, code, mode] = args[..] else { unreachable!() };
        let image = match width {
            0 => history::<0>(n, reverse, code, mode),
            1 => history::<1>(n, reverse, code, mode),
            2 => history::<2>(n, reverse, code, mode),
            3 => history::<3>(n, reverse, code, mode),
            4 => history::<4>(n, reverse, code, mode),
            5 => history::<5>(n, reverse, code, mode),
            6 => history::<6>(n, reverse, code, mode),
            8 => history::<8>(n, reverse, code, mode),
            _ => unreachable!(),
        };
        println!("{}", image.iter().map(u64::to_string).collect::<Vec<_>>().join(" "));
    }
}
