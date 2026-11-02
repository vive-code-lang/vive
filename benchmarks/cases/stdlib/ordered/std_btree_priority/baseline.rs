use std::cmp::Ordering;

#[no_mangle]
pub extern "C" fn rust_std_btree_priority(x: u64, y: u64, z: u64, w: u64, result: &mut u64) -> bool {
    let order: u64 = match (x, z).cmp(&(y, w)) {
        Ordering::Less => 0,
        Ordering::Equal => 1,
        Ordering::Greater => 2,
    };
    *result = order.wrapping_mul(33).wrapping_add(z).wrapping_mul(33).wrapping_add(w).wrapping_add(1);
    true
}
