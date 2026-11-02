use std::convert::TryInto;
use std::slice;

#[no_mangle]
pub unsafe extern "C" fn rust_reverse_find(data: *const u8, size: usize, target: u64, used: *mut u64) -> bool {
    let input = slice::from_raw_parts(data, size);
    *used = input.iter().rposition(|&x| u64::from(x) != target).map_or(0, |i| i + 1) as u64;
    true
}
#[no_mangle]
pub unsafe extern "C" fn rust_words(data: *const u8, size: usize, target: u64, used: *mut u64) -> bool {
    let mut input = slice::from_raw_parts(data, size);
    let Some((&last, rest)) = input.split_last() else {
        *used = 0;
        return true;
    };
    if u64::from(last) != target {
        *used = size as u64;
        return true;
    }
    input = rest;
    let repeated = target * 0x0101010101010101u64;
    while input.len() >= 8 {
        let (rest, last) = input.split_at(input.len() - 8);
        let lanes = u64::from_le_bytes(last.try_into().unwrap()) ^ repeated;
        if lanes != 0 {
            *used = (input.len() - lanes.leading_zeros() as usize / 8) as u64;
            return true;
        }
        input = rest;
    }
    *used = input.iter().rposition(|&x| u64::from(x) != target).map_or(0, |i| i + 1) as u64;
    true
}
