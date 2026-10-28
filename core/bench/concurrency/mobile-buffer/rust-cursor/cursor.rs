// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//! Synchronous fixture only: callers provide valid pointers and live,
//! exclusively used handles. Every opened handle is closed exactly once.

#[cfg(not(target_pointer_width = "64"))]
compile_error!("this fixture uses 64-bit handle transport");

use std::sync::atomic::{AtomicU64, Ordering};

struct Cursor {
    next: u64,
    remaining: u64,
}

static LIVE: AtomicU64 = AtomicU64::new(0);

#[no_mangle]
pub unsafe extern "C" fn rf_cursor_open(start: u64, count: u64, out: *mut u64) -> bool {
    let cursor = Box::new(Cursor { next: start, remaining: count });
    *out = Box::into_raw(cursor) as usize as u64;
    LIVE.fetch_add(1, Ordering::SeqCst);
    true
}

#[no_mangle]
pub unsafe extern "C" fn rf_cursor_next(handle: u64, out: *mut u64) -> bool {
    let cursor = &mut *(handle as usize as *mut Cursor);
    if cursor.remaining == 0 {
        return false;
    }
    *out = cursor.next;
    cursor.next = cursor.next.wrapping_add(1);
    cursor.remaining -= 1;
    true
}

#[no_mangle]
pub unsafe extern "C" fn rf_cursor_close(handle: u64) -> bool {
    drop(Box::from_raw(handle as usize as *mut Cursor));
    LIVE.fetch_sub(1, Ordering::SeqCst);
    true
}

#[no_mangle]
pub extern "C" fn rf_cursor_live_for_test() -> u64 {
    LIVE.load(Ordering::SeqCst)
}
