#[no_mangle]
pub unsafe extern "C" fn ordinary_state(
    table: *const Table,
    key: u64,
    present: *mut u64,
    count: *mut u64,
) -> i32 {
    let table = &*table;
    *present = u64::from(table.contains_key(&key));
    *count = table.len() as u64;
    1
}

#[no_mangle]
pub unsafe extern "C" fn ordinary_edit(table: *mut Table, key: u64, result: *mut u64) -> i32 {
    use std::collections::hash_map::Entry;

    let table = &mut *table;
    match table.entry(key) {
        Entry::Occupied(_) => return 0,
        Entry::Vacant(slot) => {
            slot.insert(Box::new([key, key ^ 90]));
        }
    }
    *result = table[&key][1];
    i32::from(table.remove(&key).is_some())
}
