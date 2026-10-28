fn mix(h: &mut u64, value: u64) {
    *h = h.wrapping_mul(33).wrapping_add(value);
}

fn observe<T>(view: &[T], mode: u64, h: &mut u64, tag: &impl Fn(&T) -> u64) {
    mix(h, view.len() as u64);
    if !matches!(mode, 1 | 3) && !view.is_empty() {
        mix(h, tag(&view[0]));
        mix(h, tag(&view[view.len() - 1]));
    }
}

fn lifecycle<T>(n: usize, mode: u64, make: impl Fn(u64) -> T, tag: impl Fn(&T) -> u64) -> u64 {
    let mut vec = Vec::with_capacity(n);
    for i in 0..n as u64 {
        vec.push(make(i.wrapping_mul(2654435761).wrapping_add(97)));
    }
    let mut h = 7;
    if matches!(mode, 1 | 2) {
        let mut iter = vec.into_iter();
        for step in 0.. {
            let view = iter.as_slice();
            observe(view, mode, &mut h, &tag);
            if view.is_empty() { break; }
            let item = if mode == 2 && step % 2 == 1 { iter.next_back() } else { iter.next() };
            mix(&mut h, tag(&item.unwrap()));
        }
        return h;
    }
    if mode >= 3 {
        let bounds = match mode {
            3 => 0..n,
            4 => n / 4..n - n / 4,
            5 => 0..n / 2,
            _ => n / 2..n / 2,
        };
        let mut drain = vec.drain(bounds);
        for step in 0.. {
            let view = drain.as_slice();
            observe(view, mode, &mut h, &tag);
            if view.is_empty() || (mode == 5 && step == 1) { break; }
            let item = if mode == 4 && step % 2 == 1 { drain.next_back() } else { drain.next() };
            mix(&mut h, tag(&item.unwrap()));
        }
    }
    mix(&mut h, vec.len() as u64);
    while let Some(item) = vec.pop() { mix(&mut h, tag(&item)); }
    h
}

#[no_mangle]
pub extern "C" fn run_cursor_word(n: u64, mode: u64, result: &mut u64) -> bool {
    *result = lifecycle(n as usize, mode, |x| x, |x| *x);
    true
}

#[no_mangle]
pub extern "C" fn run_cursor_owner(n: u64, mode: u64, result: &mut u64) -> bool {
    *result = lifecycle(n as usize, mode, |x| Box::new([x, x ^ 90]), |x| x[0]);
    true
}
