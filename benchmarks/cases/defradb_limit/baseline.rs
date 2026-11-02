// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod borrowed_frame;

#[no_mangle]
pub unsafe extern "C" fn rust_defradb_limit(frame: *const u64, count: usize, action: *mut u64) -> bool {
    if !borrowed_frame::admits(frame, count, 5, action) {
        return false;
    }
    let [bounded, limit, offset, row, returned] = *frame.cast::<[u64; 5]>();
    *action = if bounded != 0 && returned >= limit {
        0
    } else if row.wrapping_add(1) <= offset {
        1
    } else {
        2
    };
    true
}
