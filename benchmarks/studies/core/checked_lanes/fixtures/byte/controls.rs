use std::slice;

fn blend(a: &[u8], b: &[u8], out: &mut [u8]) {
    for ((x,y),dst) in a.iter().zip(b).zip(out) { *dst = x ^ y; }
}
fn sum_unless(a: &[u8], b: &[u8], out: &mut [u8], reject: u64) -> bool {
    for ((x,y),dst) in a.iter().zip(b).zip(out) {
        if u64::from(*x) == reject { return false; }
        let Some(value) = x.checked_add(*y) else { return false };
        *dst = value;
    }
    true
}
#[no_mangle]
pub unsafe extern "C" fn rust_xor(a: *const u8,b: *const u8,out: *mut u8,n: usize) {
    blend(slice::from_raw_parts(a,n),slice::from_raw_parts(b,n),slice::from_raw_parts_mut(out,n))
}
#[no_mangle]
pub unsafe extern "C" fn rust_sum(a: *const u8,b: *const u8,out: *mut u8,n: usize,reject: u64) -> bool {
    sum_unless(slice::from_raw_parts(a,n),slice::from_raw_parts(b,n),slice::from_raw_parts_mut(out,n),reject)
}
