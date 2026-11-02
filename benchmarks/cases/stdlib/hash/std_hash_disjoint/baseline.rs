include!("original/stock.rs");

fn selected<const N: usize>(n: u64, reverse: u64, code: u64) -> Option<u64> {
    let mut map = HashMap::with_capacity(n as usize);
    for i in 0..n {
        let rank = if reverse == 0 { i } else { n - 1 - i };
        map.insert(owned_key(rank), Box::new([rank + 700, (rank + 700) ^ 90]));
    }
    let queries = std::array::from_fn::<_, N, _>(|i| owned_key((code >> (4 * i)) & 15));
    // get_disjoint_mut panics on a repeated present key. Model the checked
    // refusal before calling it, so this control also runs with panic=abort.
    let duplicate = queries.iter().enumerate().any(|(i, k)| queries[..i].contains(k) && map.contains_key(k));
    let mut projection = 0;
    if !duplicate {
        let found = map.get_disjoint_mut(queries.each_ref());
        projection = 256;
        drop(queries);
        for (i, value) in found.into_iter().enumerate() {
            if let Some(value) = value {
                if value[0] != 700 + ((code >> (4 * i)) & 15) { return None; }
                projection |= 1 << i;
            }
        }
    }
    if map.into_iter().any(|(key, value)| value[0] != key[0] + 600) { return None; }
    Some(projection)
}

#[no_mangle]
pub extern "C" fn disjoint(n: u64, reverse: u64, width: u64, code: u64, out: &mut u64) -> bool {
    let selected = match width {
        0 => selected::<0>(n, reverse, code),
        2 => selected::<2>(n, reverse, code),
        4 => selected::<4>(n, reverse, code),
        8 => selected::<8>(n, reverse, code),
        _ => None,
    };
    if let Some(mask) = selected { *out = mask; true } else { false }
}
