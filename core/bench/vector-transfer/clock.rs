fn lifecycle<T>(n: usize, mode: u64, make: impl Fn(u64) -> T, tag: impl Fn(&T) -> u64) -> u64 {
    let (a, b, ca, cb) = match mode {
        0..=2 => {
            let a = n / 2;
            let b = n - a;
            (a, b, if mode == 2 { a } else { n }, b)
        }
        6 => (n, 0, 0, 0),
        7 | 8 => { let a = n - n / 4; (a, 0, a, 0) }
        _ => (n, 0, n, 0),
    };
    let item = |i: usize| make((i as u64).wrapping_mul(2654435761).wrapping_add(97));
    let mut v = Vec::with_capacity(ca);
    let mut donor = Vec::with_capacity(cb);
    for i in 0..a { v.push(item(i)); }
    for i in a..a+b { donor.push(item(i)); }
    match mode {
        1 | 2 => v.append(&mut donor),
        3..=5 => {
            let at = match mode { 3 => n/2, 4 => 0, _ => n };
            donor = v.split_off(at);
        }
        7 | 8 => {
            if mode == 7 { v.try_reserve(n-a).unwrap(); } else { v.try_reserve_exact(n-a).unwrap(); }
            for i in a..n { v.push(item(i)); }
        }
        _ => {}
    }
    let mut h = 7u64;
    for mut out in [donor, v] {
        h = h.wrapping_mul(33).wrapping_add(out.len() as u64);
        while let Some(item) = out.pop() { h = h.wrapping_mul(33).wrapping_add(tag(&item)); }
    }
    h
}

#[no_mangle]
pub extern "C" fn run_transfer_word(n: u64, mode: u64, result: &mut u64) -> bool {
    *result = lifecycle(n as usize, mode, |x| x, |x| *x);
    true
}
#[no_mangle]
pub extern "C" fn run_transfer_owner(n: u64, mode: u64, result: &mut u64) -> bool {
    *result = lifecycle(n as usize, mode, |x| Box::new([x, x ^ 90]), |x| x[0]);
    true
}
