// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#[no_mangle]
pub unsafe extern "C" fn rust_db_head_compose(slot: u64, first: u64, absent: u64,
                                              ahead: u64, live: u64, source: *mut u64) -> bool {
    *source = match first {
        0 => slot,
        1..=3 => if [absent,ahead,live][first as usize - 1] == 0 { 0 } else { first },
        _ => return false,
    };
    true
}
