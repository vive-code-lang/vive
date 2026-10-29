enum Row {
    One(u64),
    Two(u64, u64),
}

#[no_mangle]
pub extern "C" fn rust_layout() -> usize { std::mem::size_of::<Row>() }

#[no_mangle]
pub extern "C" fn rust_table(n: u64, mut x: u64, mode: u64, out: &mut u64) -> bool {
    let mut rows = Vec::new();
    if rows.try_reserve_exact(n as usize).is_err() { return false; }
    for i in 0..n {
        x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let arm = match mode { 0 => 0, 1 => i & 1, _ => x >> 63 };
        rows.push(if arm == 0 { Row::One(x) } else { Row::Two(x, x ^ i) });
    }
    let mut digest = 14695981039346656037u64;
    while let Some(row) = rows.pop() {
        let value = match row {
            Row::One(v) => v,
            Row::Two(a, b) => a.wrapping_add(b.wrapping_mul(3)),
        };
        digest = (digest ^ value).wrapping_mul(1099511628211);
    }
    *out = digest;
    true
}

