use std::collections::BTreeSet;

fn walk<'a>(mut range: impl DoubleEndedIterator<Item = &'a u64>, mixed: bool, h: &mut u64) {
    let mut back = false;
    loop {
        let key = if back { range.next_back() } else { range.next() };
        let Some(key) = key else { break };
        *h = h.wrapping_mul(33).wrapping_add(*key);
        back ^= mixed;
    }
}

#[no_mangle]
pub extern "C" fn run_set_ranges(n: u64, mode: u64, out: &mut u64) -> bool {
    let mut set = BTreeSet::new();
    for i in 0..n {
        let key = if i % 2 == 0 { i / 2 } else { n - i / 2 - 1 };
        set.insert(key);
    }
    let mut h = 7 + set.len() as u64;
    if (1..4).contains(&mode) {
        let width = if mode == 1 { 1 } else { 16 };
        for i in (0..n).step_by(16) {
            let lo = (i * 4093 + 17) & (n - 1);
            walk(set.range(lo..lo + width), mode == 3, &mut h);
        }
    } else if mode >= 4 {
        for _ in 0..if mode == 4 { 1 } else { 16 } {
            walk(set.range(..), true, &mut h);
        }
    }
    *out = h;
    true
}
