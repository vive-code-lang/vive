// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod byte_abi;

#[no_mangle]
pub unsafe extern "C" fn rust_db_regolith_match(bytes: *mut u8, size: usize, start: u64,
                                                stop: u64, mut dest: u64, next: *mut u64) -> bool {
    if !byte_abi::with_result(bytes, size, next) { return false }
    let output = if size == 0 { &mut [] } else { std::slice::from_raw_parts_mut(bytes, size) };
    for i in start..stop {
        let Some(&value) = output.get(i as usize) else { return false };
        let Some(slot) = output.get_mut(dest as usize) else { return false };
        *slot = value;
        dest += 1;
    }
    *next = dest;
    true
}
