#[no_mangle]
pub extern "C" fn run_ring_walk(cap: u64, queries: u64, result: &mut u64) -> bool {
    let storage: Vec<u64> = (0..cap).map(|i| i.wrapping_mul(2654435761).wrapping_add(109)).collect();
    let cap = storage.len();
    let (mut pos, mut h, mut seed) = (0, 7u64, 11u64);
    for i in 0..queries {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        let n = (((seed >> 16) & 31) as usize).min(cap);
        let (prefix, suffix) = storage.split_at(pos);
        let first = n.min(suffix.len());
        let second = n - first;
        h = h.wrapping_mul(33).wrapping_add(first as u64);
        for &value in suffix[..first].iter().chain(&prefix[..second]) {
            h = h.wrapping_mul(33).wrapping_add(value);
        }
        let accepted = if i & 7 == 0 { n / 2 } else { n };
        let room = cap - pos;
        pos = if accepted < room { pos + accepted } else { accepted - room };
    }
    *result = h.wrapping_mul(33).wrapping_add(pos as u64);
    true
}
