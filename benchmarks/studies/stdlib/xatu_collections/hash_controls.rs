include!("packed_controls.rs");

extern "C" { fn map_phase_mark(edge: u64) -> bool; fn map_removal_mark(edge: u64) -> bool; }

fn digest_word(h: u64, v: u64) -> u64 { h.wrapping_mul(33).wrapping_add(v) }

#[no_mangle]
pub extern "C" fn rust_map_series(n: u64, salt: u64, reserve: u64, out: &mut u64) -> bool {
    let mut table = std::collections::HashMap::with_capacity(reserve as usize);
    for i in 0..n { let k = salt.wrapping_add(i); table.insert(k, k ^ 90); }
    *out = (0..n).fold(7, |h, i| digest_word(h, table[&salt.wrapping_add(i)]));
    true
}

#[no_mangle]
pub extern "C" fn rust_set_series(n: u64, salt: u64, reserve: u64, out: &mut u64) -> bool {
    let mut table = std::collections::HashSet::with_capacity(reserve as usize);
    table.extend((0..n).map(|i| salt.wrapping_add(i)));
    *out = (0..n).fold(7, |h, i| digest_word(h, *table.get(&salt.wrapping_add(i)).unwrap() ^ 90));
    true
}

fn phase_key(mut x: u64, shape: u64) -> u64 {
    match shape {
        1 => {
            x = (x ^ (x >> 30)).wrapping_mul(13_787_848_793_156_543_929);
            x = (x ^ (x >> 27)).wrapping_mul(10_723_151_780_598_845_931);
            x ^ (x >> 31)
        }
        2 => x << 8,
        _ => x,
    }
}

#[no_mangle]
pub extern "C" fn rust_phases(n: u64, batch: u64, salt: u64, reserve: u64, shape: u64,
                              out: &mut u64) -> bool {
    let mut tables: Vec<_> = (0..batch).map(|_| std::collections::HashMap::with_capacity(reserve as usize)).collect();
    unsafe { map_phase_mark(1); }
    for (j, table) in tables.iter_mut().enumerate() {
        for i in 0..n {
            let k = phase_key(salt + (j as u64 & 255) + i, shape);
            table.insert(k, k ^ 90);
        }
    }
    unsafe { map_phase_mark(2); map_phase_mark(3); }
    let mut h = 7;
    for (j, table) in tables.iter().enumerate() {
        for i in 0..n { h = digest_word(h, table[&phase_key(salt + (j as u64 & 255) + i, shape)]); }
    }
    unsafe { map_phase_mark(4); map_phase_mark(5); }
    drop(tables);
    unsafe { map_phase_mark(6); }
    *out = h;
    true
}

#[no_mangle]
pub unsafe extern "C" fn rust_removal(keys: *const u8, key_bytes: usize,
                                      queries: *const u8, query_bytes: usize,
                                      reserve: u64, out: &mut u64) -> bool {
    let mut table = HashMap::<Box<[u8]>, Box<[u64; 2]>, BuildHasherDefault<PackedHasher>>
        ::with_capacity_and_hasher(reserve as usize, Default::default());
    for (id, key) in records(std::slice::from_raw_parts(keys, key_bytes)).enumerate() {
        table.entry(key.into()).or_insert_with(|| Box::new([id as u64, id as u64 ^ 90]));
    }
    let mut h = 7;
    map_removal_mark(1);
    for key in records(std::slice::from_raw_parts(queries, query_bytes)) {
        h = match table.remove(key) {
            Some(value) => digest_word(digest_word(h, value[0]), value[1]),
            None => digest_word(h, 257),
        };
    }
    map_removal_mark(2);
    *out = digest_word(h, table.len() as u64);
    true
}
