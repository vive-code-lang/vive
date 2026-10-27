use std::collections::BTreeSet;
use std::hint::black_box;

fn ends(mut h: u64, set: &BTreeSet<u64>) -> u64 {
    h = h.wrapping_mul(33);
    if let Some(&first) = set.first() {
        h = h.wrapping_add(1).wrapping_mul(33).wrapping_add(first);
        h = h.wrapping_mul(33).wrapping_add(*set.last().unwrap());
    }
    h
}

#[no_mangle]
pub extern "C" fn run_set_relations(n: u64, mode: u64, out: &mut u64) -> bool {
    let scenario = mode / 2;
    let skew = matches!(scenario, 3 | 4);
    let size = if skew { n.div_ceil(32) } else { n };
    let step = if skew { 64 } else { 2 };
    let base_a = if scenario == 4 { 4 * n } else { 0 };
    let base_b = match scenario { 1 => 1, 2 => 2 * n, _ => 0 };
    let (mut a, mut b) = (BTreeSet::new(), BTreeSet::new());
    for i in (0..size).rev() { a.insert(base_a + i * step); }
    for i in 0..n { b.insert(base_b + i * 2); }
    let mut h = 7 + size + n;
    if mode & 1 != 0 {
        for _ in 0..if scenario == 5 { 128 } else { 8 } {
            let (a, b) = (black_box(&a), black_box(&b));
            if scenario == 5 {
                h = ends(ends(h, a), b);
            } else {
                let yes = if matches!(scenario, 0 | 3) { a.is_subset(b) } else { a.is_disjoint(b) };
                h = h.wrapping_mul(33).wrapping_add(yes as u64);
            }
        }
    }
    *out = h;
    true
}
