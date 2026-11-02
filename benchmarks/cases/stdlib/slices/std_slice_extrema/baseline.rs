struct Row { key: u64, id: u64 }

fn order_pair<'a>(a: &'a Row, b: &'a Row) -> (&'a Row, &'a Row) {
    if a.key <= b.key { (a, b) } else { (b, a) }
}

fn minmax(rows: &[Row]) -> (&Row, &Row) {
    let (mut low, mut high, rest) = if rows.len() % 2 == 1 {
        (&rows[0], &rows[0], &rows[1..])
    } else {
        let (a, b) = order_pair(&rows[0], &rows[1]);
        (a, b, &rows[2..])
    };
    for pair in rest.chunks_exact(2) {
        let (a, b) = order_pair(&pair[0], &pair[1]);
        if a.key < low.key { low = a; }
        if b.key >= high.key { high = b; }
    }
    (low, high)
}

#[no_mangle]
pub extern "C" fn run_order_queries(n: u64, mode: u64, result: &mut u64) -> bool {
    let data: Vec<Row> = (0..n).map(|i| {
        let key = match mode { 0 => i >> 2, 1 => (n-i) >> 2, _ => i.wrapping_mul(2654435761) >> 8 & 31 };
        Row { key, id: i }
    }).collect();
    let mut h = 7u64;
    for q in 0..64 {
        let start = (n/2).min(q*7 & 31) as usize;
        let trim = (n/2).min(q*11 & 31) as usize;
        let s = &data[start..data.len()-trim];
        h = match mode {
            0 => h.wrapping_mul(33).wrapping_add(s.windows(2).position(|p| p[1].key < p[0].key)
                      .map_or(s.len(), |i| i+1) as u64),
            1 => h.wrapping_mul(33).wrapping_add(s.is_sorted_by_key(|r| r.key) as u64),
            _ if s.is_empty() => h.wrapping_mul(1089),
            _ => {
                let (lo, hi) = if mode == 2 { minmax(s) } else {
                    (s.iter().min_by_key(|r| r.key).unwrap(), s.iter().max_by_key(|r| r.key).unwrap())
                };
                h.wrapping_mul(33).wrapping_add(lo.id).wrapping_mul(33).wrapping_add(hi.id)
            }
        };
    }
    *result = h;
    true
}
