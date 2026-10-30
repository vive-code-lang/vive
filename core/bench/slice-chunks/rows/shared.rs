use std::io::{self, BufRead};

fn inspect<const N: usize>(slice: &[u64], reverse: bool, index: usize, n: usize, out: &mut [u64]) {
    let (rows, rest) = if reverse {
        let (rest, rows) = slice.as_rchunks::<N>();
        (rows, rest)
    } else {
        slice.as_chunks::<N>()
    };
    out[0] = rows.len() as u64;
    out[3] = rest.len() as u64;
    out[4] = 1;
    out[5+n..5+n+rest.len()].copy_from_slice(rest);
    if let Some(row) = rows.get(index) {
        out[1] = 1;
        out[2] = N as u64;
        out[5..5+N].copy_from_slice(row);
    }
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let values: Vec<usize> = line.unwrap().split_whitespace().map(|v| v.parse().unwrap()).collect();
        let [n, width, reverse, first, _, index, end, deny] = values[..] else { panic!() };
        let mut out = vec![0; 5+2*n];
        let ok = n == 0 || deny != 0;
        let mut result = 0;
        if ok {
            let words: Vec<u64> = (0..n as u64).map(|i| 5*i+11).collect();
            if let Some(view) = words.get(first..end) {
                let mut visit = || match width {
                    0 => inspect::<0>(view, reverse != 0, index, n, &mut out),
                    1 => inspect::<1>(view, reverse != 0, index, n, &mut out),
                    2 => inspect::<2>(view, reverse != 0, index, n, &mut out),
                    3 => inspect::<3>(view, reverse != 0, index, n, &mut out),
                    5 => inspect::<5>(view, reverse != 0, index, n, &mut out),
                    8 => inspect::<8>(view, reverse != 0, index, n, &mut out),
                    16 => inspect::<16>(view, reverse != 0, index, n, &mut out),
                    _ => unreachable!(),
                };
                result = u64::from(std::panic::catch_unwind(std::panic::AssertUnwindSafe(&mut visit)).is_ok());
            }
        }
        print!("{} {} {}", u64::from(ok), result, u64::from(n != 0));
        for value in out { print!(" {value}"); }
        println!();
    }
}
