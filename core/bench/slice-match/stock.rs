use std::io::{self, BufRead};

fn value(n: u64, i: u64, shape: u64) -> Box<[u64]> {
    let key = match shape {
        1 => n.wrapping_sub(i) >> 1,
        2 if i == n.wrapping_sub(1) => 0,
        3 => 2,
        _ => i >> 1,
    };
    Box::from([key, key ^ 90])
}

fn digest(rest: &[Box<[u64]>]) -> u64 {
    rest.iter().flat_map(|v| v.iter()).fold(97 + rest.len() as u64, |h, x| h.wrapping_mul(33).wrapping_add(*x))
}

fn run([n,k,offset,shape,mode,op]: [u64;6]) -> Option<u64> {
    let data: Vec<_> = (0..n).map(|i| value(n,i,shape)).collect();
    let separate;
    let pat = if mode == 3 {
        data.get(offset as usize..offset.checked_add(k)? as usize)?
    } else {
        separate = (0..k).map(|i| {
            let mut item = value(n,offset.wrapping_add(i),shape);
            if (mode == 1 && i == 0) || (mode == 2 && i+1 == k) {
                item[0] ^= 1024;
                item[1] ^= 1024;
            }
            item
        }).collect::<Vec<_>>();
        &separate
    };
    Some(match op {
        0 => pat.first().map_or(31, |needle| 13 + data.contains(needle) as u64),
        1 => 13 + data.starts_with(pat) as u64,
        2 => 13 + data.ends_with(pat) as u64,
        3 => data.strip_prefix(pat).map_or(47, digest),
        4 => data.strip_suffix(pat).map_or(47, digest),
        5 => 13 + data.is_sorted() as u64,
        6 => pat.first().map_or(u64::MAX, |item| item[0]),
        7 => pat.last().map_or(u64::MAX, |item| item[0]),
        8 => pat.is_empty() as u64,
        9 => 13 + (data == pat) as u64,
        _ => unreachable!(),
    })
}

fn main() {
    for input in io::stdin().lock().lines() {
        let line = input.unwrap();
        let args: Vec<u64> = line.split_whitespace().map(|v| v.parse().unwrap()).collect();
        match run(args.try_into().unwrap()) {
            Some(value) => println!("1 {value}"),
            None => println!("0 0"),
        }
    }
}
