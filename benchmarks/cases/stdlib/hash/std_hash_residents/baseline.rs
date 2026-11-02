fn duty(tag: u64) -> Box<[u64; 2]> { Box::new([tag, tag ^ 90]) }

#[no_mangle]
pub extern "C" fn visit(mask: u64, replace: u64, out: &mut u64) -> bool {
    let mut cells: Vec<_> = (0..8).map(|i| (mask & (1 << i) != 0).then(|| duty(i + 10))).collect();
    let mut cursor = cells.iter_mut().flatten();
    let (first, second) = (cursor.next(), cursor.next());
    let count = u64::from(first.is_some()) + u64::from(second.is_some());
    if let (Some(a), Some(b)) = (first, second) {
        if replace != 0 { *a = duty(90); } else { std::mem::swap(a, b); }
    }
    let sum = cells.into_iter().enumerate().filter_map(|(i, cell)| cell.map(|v| i as u64 + v[0]))
        .fold(0u64, |h, v| h.wrapping_mul(257).wrapping_add(v));
    *out = sum.wrapping_mul(257).wrapping_add(count);
    true
}
