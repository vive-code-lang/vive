fn insert_gap<T>(
    capacity: u64,
    stride: u64,
    cut: u64,
    extra: u64,
    output: &mut u64,
    make: impl Fn(u64) -> T,
    fold: impl Fn(u64, T) -> u64,
) -> bool {
    let mut slots: Vec<Option<T>> = (0..capacity)
        .map(|index| (stride != 0 && index & (stride - 1) == 0).then(|| make(index)))
        .collect();
    if cut > capacity {
        return false;
    }
    let cut = cut as usize;
    slots.splice(cut..cut, std::iter::repeat_with(|| None).take(extra as usize));
    *output = slots.into_iter().fold(17u64, |hash, slot| {
        let next = hash.wrapping_mul(33);
        slot.map_or(next, |value| fold(next, value))
    });
    true
}

#[no_mangle]
pub extern "C" fn rust_words(n: u64, stride: u64, cut: u64, extra: u64, out: &mut u64) -> bool {
    insert_gap(n, stride, cut, extra, out, |i| i + 11, u64::wrapping_add)
}

#[no_mangle]
pub extern "C" fn rust_owners(n: u64, stride: u64, cut: u64, extra: u64, out: &mut u64) -> bool {
    insert_gap(
        n, stride, cut, extra, out,
        |i| Box::<[u64]>::from([i + 11, i ^ 90]),
        |hash, owner| hash.wrapping_add(owner[0]).wrapping_mul(33).wrapping_add(owner[1]),
    )
}
