fn run<T: Ord>(n: u64, mode: u64, key: impl Fn(u64) -> T, out: &mut u64) -> bool {
    let mut data = Vec::with_capacity(n as usize);
    let mut queries = Vec::with_capacity(n as usize);
    for i in 0..n {
        let base = 2 * (i / 3);
        data.push(key(base));
        queries.push(key(base + (i & 1)));
    }
    let mut h = 0u64;
    for i in 0..n {
        let idx = if mode & 1 == 0 { i } else { (i.wrapping_mul(2654435761) + 109) & (n-1) };
        let (start,end) = if mode < 2 { (0,n) } else { (idx.saturating_sub(32),n.min(idx+33)) };
        let q = &queries[idx as usize];
        let window = &data[start as usize..end as usize];
        let (position, found) = match i % 3 {
            0 => (window.partition_point(|x| x < q), false),
            1 => (window.partition_point(|x| x <= q), false),
            _ => {
                let pos = window.partition_point(|x| x < q);
                (pos, window.get(pos) == Some(q))
            }
        };
        h = h.wrapping_mul(33).wrapping_add(start + position as u64).wrapping_mul(33)
             .wrapping_add(u64::from(found));
    }
    *out = h;
    true
}

#[no_mangle]
pub extern "C" fn run_search_words(n: u64, mode: u64, out: &mut u64) -> bool {
    run(n, mode, |x| x, out)
}
#[no_mangle]
pub extern "C" fn run_search_owners(n: u64, mode: u64, out: &mut u64) -> bool {
    run(n, mode, |x| Box::<[u64]>::from([x, x ^ 90]), out)
}
