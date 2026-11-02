// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod borrowed_frame;

#[no_mangle]
pub unsafe extern "C" fn rust_defradb_cursor(frame: *const u64, count: usize, action: *mut u64) -> bool {
    if !borrowed_frame::admits(frame, count, 4, action) {
        return false;
    }
    let [populated, state, indexed, buffered] = *frame.cast::<[u64; 4]>();
    *action = match (populated, state) {
        (0, _) => u64::from(indexed == 0),
        (_, 0) => if buffered == 0 { 3 } else { 2 },
        (_, 1) => 3,
        _ => return false,
    };
    true
}
