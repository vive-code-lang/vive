use std::cmp::Ordering;
use std::slice;

fn valid(ptr: usize, len: usize) -> bool {
    len == 0 || ptr != 0 && len - 1 <= usize::MAX - ptr
}

fn overlaps(a: usize, n: usize, b: usize, m: usize) -> bool {
    n != 0 && m != 0 && if a <= b { b - a < n } else { a - b < m }
}

#[no_mangle]
pub unsafe extern "C" fn vive_entry(left: *const u8, n: usize, right: *const u8, m: usize,
                                    result: *mut u64) -> bool {
    let (a, b, out) = (left as usize, right as usize, result as usize);
    if !valid(out, 8) || !valid(a, n) || !valid(b, m)
        || overlaps(a, n, out, 8) || overlaps(b, m, out, 8) { return false; }
    if n > isize::MAX as usize || m > isize::MAX as usize { return false; }
    let order = if n == 0 || m == 0 {
        n.cmp(&m)
    } else {
        slice::from_raw_parts(left, n).cmp(slice::from_raw_parts(right, m))
    };
    *result = match order { Ordering::Less => 0, Ordering::Equal => 1, Ordering::Greater => 2 };
    true
}
