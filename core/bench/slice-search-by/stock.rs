use std::{cmp::Ordering, io::{self, BufRead}};

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let args: Vec<u64> = line.split_whitespace().map(|x| x.parse().unwrap()).collect();
        let [n, needle, mode, wanted] = args[..] else { panic!("expected four words") };
        let entries: Vec<_> = (0..n).map(|i| {
            let key = (i >> 2) * 2;
            Box::new([if mode == 1 { u64::MAX - key } else { key }, i])
        }).collect();
        let mut step = 0;
        let mut token = 0;
        let mut observe = |id, order: Ordering| {
            if step == wanted {
                let code = match order { Ordering::Less => 0, Ordering::Equal => 1, Ordering::Greater => 2 };
                token = id * 4 + code + 1;
            }
            step += 1;
            order
        };
        let result = match mode {
            2 => entries.binary_search_by_key(&needle, |p| {
                let key = p[0] >> 1;
                observe(p[1], key.cmp(&needle));
                key
            }),
            3 => Err(entries.partition_point(|p| {
                let before = p[0] < needle;
                observe(p[1], if before { Ordering::Less } else { Ordering::Greater });
                before
            })),
            _ => {
                let mut calls = 0;
                entries.binary_search_by(|p| {
                    let order = match mode {
                        1 => (u64::MAX - needle).cmp(&p[0]),
                        5 if calls % 2 == 0 => Ordering::Greater,
                        5 => Ordering::Less,
                        _ => p[0].cmp(&needle),
                    };
                    calls += 1;
                    observe(p[1], order)
                })
            },
        };
        let result = match result { Ok(pos) => 2*pos + 1, Err(pos) => 2*pos };
        println!("{}", (result as u64) << 32 | token);
    }
}
