// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
const LANES: usize = 128;
const ROUNDS: usize = 64;

struct Row {
    count: u64,
    weights: [u64; LANES],
}

#[no_mangle]
pub extern "C" fn rust_slot_restore(n: u64, mask: u64, seed: u64, out: &mut u64) -> bool {
    let n = n as usize;
    let lane = seed as usize % LANES;
    let mut table = Vec::new();
    if table.try_reserve_exact(n).is_err() { return false; }
    for i in 0..n {
        let mut row = Row { count: 0, weights: [0; LANES] };
        row.weights[lane] = seed.wrapping_add(i as u64);
        table.push(row);
    }
    for _ in 0..ROUNDS {
        for i in 0..n {
            let j = i ^ mask as usize;
            if j == i || j >= n { return false; }
            let value = table[j].count.wrapping_add(table[j].weights[lane]);
            table[i].count = table[i].count.wrapping_add(value);
        }
    }
    *out = table.iter().fold(0_u64, |sum, r| sum.wrapping_mul(31).wrapping_add(r.count));
    true
}
