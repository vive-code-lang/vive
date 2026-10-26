fn finish<T>(n: u64, mode: u64, out: &mut u64, make: impl Fn(u64) -> T,
             fold: impl Fn(u64, T) -> u64) -> bool {
    let mut items: Vec<_> = (0..n).map(make).collect();
    let cut = if mode == 3 { n } else { n / 4 * mode };
    drop(items.drain(..cut as usize));
    let mut h = items.len() as u64;
    while let Some(item) = items.pop() { h = fold(h, item); }
    *out = h;
    true
}

#[no_mangle]
pub extern "C" fn run_finish_words(n: u64, mode: u64, out: &mut u64) -> bool {
    finish(n, mode, out, |x| x, |h, x| h.wrapping_mul(33).wrapping_add(x))
}

#[no_mangle]
pub extern "C" fn run_finish_owners(n: u64, mode: u64, out: &mut u64) -> bool {
    finish(n, mode, out, |x| Box::<[u64]>::from([x, x ^ 90]), |h, x|
        h.wrapping_mul(33).wrapping_add(x[0]).wrapping_mul(33).wrapping_add(x[1]))
}
