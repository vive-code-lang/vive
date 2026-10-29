use std::collections::LinkedList;

extern "C" { fn list_start(); fn list_stop(); }

#[no_mangle]
#[inline(never)]
pub fn extract_work(list: &mut LinkedList<u64>, mask: u64, limit: u64, sum: &mut u64) -> bool {
    let mut visited = 0;
    let walk = list.extract_if(|item| {
        let old = *item;
        *item += 256 + visited;
        visited += 1;
        (mask >> (old & 7)) & 1 != 0
    });
    for item in walk.take(limit as usize) {
        *sum = sum.wrapping_mul(33) ^ item;
    }
    true
}

#[no_mangle]
pub extern "C" fn vive_measure_extract(n: u64, mask: u64, limit: u64, digest: &mut u64) -> bool {
    let mut list: LinkedList<u64> = (1..=n).collect();
    *digest = 0;
    unsafe { list_start(); }
    extract_work(&mut list, mask, limit, digest);
    unsafe { list_stop(); }
    while let Some(item) = list.pop_front() {
        *digest = digest.wrapping_mul(33) ^ item;
    }
    true
}
