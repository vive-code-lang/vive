fn run<T: Ord>(n: usize, mode: u64, make: impl Fn(u64) -> T, tag: impl Fn(&T) -> u64) -> u64 {
    let (k, base) = match mode {
        1 => (1, n.wrapping_sub(1)),
        3 => (n/2, n-n/2),
        2 | 4 | 5 => (n/2, 0),
        _ => (0, 0),
    };
    let word = |i: usize| (i as u64).wrapping_mul(33).wrapping_add(7);
    let mut data = Vec::with_capacity(n);
    for i in 0..n {
        data.push(make(if mode == 7 && i+1 == n { 0 } else { word(i) }));
    }
    let mut pat = Vec::with_capacity(k);
    for i in 0..k {
        let mut v = word(base.wrapping_add(i));
        if mode == 4 && i+1 == k { v ^= 1024; }
        pat.push(make(v));
    }
    let sum = data.iter().fold(0u64, |s, v| s.wrapping_add(tag(v)));
    let result = match mode {
        0 => 7,
        1 => 13 + data.contains(&pat[0]) as u64,
        2 | 4 => 13 + data.starts_with(&pat) as u64,
        3 => 13 + data.ends_with(&pat) as u64,
        5 => data.strip_prefix(&pat[..]).map_or(47, |r| 97 + r.len() as u64),
        6 | 7 => 13 + data.is_sorted() as u64,
        _ => unreachable!(),
    };
    sum.wrapping_mul(33).wrapping_add(result)
}

#[no_mangle]
pub extern "C" fn run_match_word(n: u64, mode: u64, result: &mut u64) -> bool {
    *result = run(n as usize, mode, |v| v, |v| *v);
    true
}

#[no_mangle]
pub extern "C" fn run_match_owner(n: u64, mode: u64, result: &mut u64) -> bool {
    *result = run(n as usize, mode, |v| Box::<[u64]>::from([v,v^90]), |v| v[0]);
    true
}
