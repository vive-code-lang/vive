fn rank(i: u64, mode: u64) -> u64 {
    match mode { 0 => i, 1 => i / 8, 2 => 0, _ => i & 1 }
}
fn fold(h: u64, v: u64) -> u64 { h.wrapping_mul(33).wrapping_add(v) }

#[no_mangle]
pub extern "C" fn run_dedup_words(n: u64, mode: u64, out: &mut u64) -> bool {
    let mut items: Vec<_> = (0..n).map(|i| rank(i, mode)).collect();
    items.dedup();
    *out = items.iter().rev().fold(items.len() as u64, |h,&v| fold(h,v));
    true
}
#[no_mangle]
pub extern "C" fn run_dedup_owners(n: u64, mode: u64, out: &mut u64) -> bool {
    let mut items: Vec<Box<[u64]>> = (0..n).map(|i| {
        let r = rank(i, mode);
        Box::<[u64]>::from([r, r ^ 90])
    }).collect();
    items.dedup();
    let mut h = items.len() as u64;
    while let Some(v) = items.pop() { h = fold(fold(h,v[0]),v[1]); }
    *out = h;
    true
}
