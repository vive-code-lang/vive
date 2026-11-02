include!("original/stock.rs");

fn filter_cost<T: Item>(n: u64, mode: u64, sparse: u64, out: &mut u64) -> bool {
    let mut map = HashMap::with_capacity(if sparse != 0 { 4 * n } else { n } as usize);
    for i in 0..n {
        map.insert(T::new((i << 6) | 11), T::new(i ^ 256));
    }
    let limit = match mode { 3 => 1, 5 => 0, _ => n + 1 };
    let (mut visited, mut erased, mut sum) = (0, 0, 0);
    let selected = |key: &T, value: &mut T| {
        visited += 1;
        let id = key.tag() >> 6;
        if mode == 4 { value.edit(value.tag() + 17); }
        mode != 0 && (!(mode == 1 || mode == 4) || id & 1 == 0)
    };
    for (key, value) in map.extract_if(selected).take(limit as usize) {
        sum += (key.tag() >> 6) + value.tag();
        erased += 1;
    }
    let remaining = map.len() as u64;
    for (key, value) in map { sum += (key.tag() >> 6) + value.tag(); }
    *out = (((7 * 33 + visited) * 33 + erased) * 33 + sum) * 33 + remaining;
    true
}

#[no_mangle]
pub extern "C" fn filter_words(n: u64, mode: u64, sparse: u64, out: &mut u64) -> bool {
    filter_cost::<u64>(n, mode, sparse, out)
}

#[no_mangle]
pub extern "C" fn filter_owners(n: u64, mode: u64, sparse: u64, out: &mut u64) -> bool {
    filter_cost::<Box<[u64]>>(n, mode, sparse, out)
}
