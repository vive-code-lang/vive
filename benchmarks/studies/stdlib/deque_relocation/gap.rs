#[no_mangle]
pub extern "C" fn run_gap_loop(iterations: u64, growth: u64, out: &mut u64) -> bool {
    let mut cells = vec![None; 16];
    cells[0] = Some(41u64);
    let (mut state, mut result) = (19u64, 0u64);
    for i in 0..iterations {
        state = state.wrapping_mul(1664525).wrapping_add(1013904223);
        let (mut count, mut cut) = (((state >> 9) & 15) as usize, (state & 31) as usize);
        let old = cells.len();
        if growth != 0 && i & 255 == 0 { count = old + 1; cut = 0; }
        let accepted = cut <= old;
        if accepted && count > old {
            cells.resize(count, None);
            cells.copy_within(cut..old, cut + count - old);
            cells[cut..cut + count - old].fill(None);
        }
        result = result.wrapping_mul(33).wrapping_add(accepted as u64);
    }
    result = result.wrapping_mul(33).wrapping_add(cells.len() as u64);
    for (i, cell) in cells.into_iter().enumerate() {
        if let Some(value) = cell {
            result = result.wrapping_mul(33).wrapping_add(i as u64).wrapping_add(value);
        }
    }
    *out = result;
    true
}
