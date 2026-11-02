#[no_mangle]
pub extern "C" fn run_sparse(cap: usize, target: usize, cut: usize, mask: u64, out: &mut u64) -> bool {
    let mut cells: Vec<Option<Box<u64>>> = (0..cap).map(|i| {
        (mask & (1 << i) != 0).then(|| Box::new(i as u64 + 10))
    }).collect();
    let ok = cut <= cap;
    if ok && target > cap {
        cells.resize_with(target, || None);
        cells[cut..].rotate_right(target - cap);
    }
    let h: u64 = if ok { 17 } else { 31 };
    *out = cells.into_iter().fold(h, |h, v| h.wrapping_mul(33).wrapping_add(v.map_or(0, |w| *w)));
    true
}
