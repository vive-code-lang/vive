#[no_mangle]
pub extern "C" fn bench_vector_dedup(n: u64, shape: u64, method: u64, spare: u64, out: &mut u64) -> bool {
    let mut values = Vec::with_capacity((n + spare) as usize);
    values.extend((0..n).map(|i| match shape { 0 => i, 1 => 0, 2 => i / 4, 3 => i & 1, _ => i * 256 }));
    let mut calls = 0u64;
    values.dedup_by(|later, earlier| {
        if method == 0 { calls += 1; later == earlier }
        else { calls += 2; (*later as u8) == (*earlier as u8) }
    });
    *out = values.into_iter().rev().fold(231 + calls, |h, x| h.wrapping_mul(33).wrapping_add(x));
    true
}
