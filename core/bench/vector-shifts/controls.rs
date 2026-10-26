struct Payload {
    first: Box<[u64]>,
    tag: u64,
    second: Box<[u64]>,
}

fn edit(n: u64, mode: u64, unordered: bool) -> u64 {
    let mut items = Vec::with_capacity(n as usize);
    for id in 0..n {
        let high = id + 71;
        items.push(Payload {
            first: Box::new([id, id ^ 90]),
            tag: id ^ 165,
            second: Box::new([high, high ^ 90]),
        });
    }
    for i in 0..n.min(64) {
        let from = if mode == 0 { 0 } else { (i * 2654435761 + 109) & (n - 1) } as usize;
        if unordered {
            let item = items.swap_remove(from);
            items.push(item);
        } else {
            let to = if mode == 0 { n - 1 } else { (i * 2246822507 + 24690) & (n - 1) } as usize;
            let item = items.remove(from);
            items.insert(to, item);
        }
    }
    let mut h = 0u64;
    while let Some(item) = items.pop() {
        for w in [item.first[0], item.first[1], item.tag, item.second[0], item.second[1]] {
            h = h.wrapping_mul(33).wrapping_add(w);
        }
    }
    h
}

#[no_mangle]
pub extern "C" fn run_ordered_edits(n: u64, mode: u64, out: &mut u64) -> bool {
    *out = edit(n, mode, false);
    true
}

#[no_mangle]
pub extern "C" fn run_swap_edits(n: u64, mode: u64, out: &mut u64) -> bool {
    *out = edit(n, mode, true);
    true
}
