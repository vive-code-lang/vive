include!("packed_controls.rs");

extern "C" {
    fn set_removal_mark(edge: u64) -> bool;
}

#[no_mangle]
pub unsafe extern "C" fn rust_set_removal(
    keys: *const u8, key_bytes: usize, queries: *const u8, query_bytes: usize,
    reserve: u64, digest: &mut u64,
) -> bool {
    use std::collections::HashSet;
    let mut residents = HashSet::<Box<[u8]>, BuildHasherDefault<PackedHasher>>
        ::with_capacity_and_hasher(reserve as usize, Default::default());
    residents.extend(records(std::slice::from_raw_parts(keys, key_bytes)).map(Box::from));
    let requests = records(std::slice::from_raw_parts(queries, query_bytes));
    let mut h = 7u64;
    set_removal_mark(1);
    for request in requests {
        if let Some(resident) = residents.take(request) {
            h = h.wrapping_mul(33).wrapping_add(resident.len() as u64);
            if let (Some(first), Some(last)) = (resident.first(), resident.last()) {
                h = h.wrapping_mul(33).wrapping_add(*first as u64)
                     .wrapping_mul(33).wrapping_add(*last as u64);
            }
        } else {
            h = h.wrapping_mul(33).wrapping_add(257);
        }
    }
    set_removal_mark(2);
    *digest = h.wrapping_mul(33).wrapping_add(residents.len() as u64);
    true
}
