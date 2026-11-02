use std::alloc::{GlobalAlloc, Layout, System};
use std::ptr::null_mut;

extern "C" {
    fn rust_allocation_request(size: usize) -> bool;
    fn rust_allocation_release();
}

struct Observed;

unsafe impl GlobalAlloc for Observed {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if rust_allocation_request(layout.size()) { System.alloc(layout) } else { null_mut() }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        if rust_allocation_request(layout.size()) { System.alloc_zeroed(layout) } else { null_mut() }
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        if rust_allocation_request(size) { System.realloc(pointer, layout, size) } else { null_mut() }
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        rust_allocation_release();
        System.dealloc(pointer, layout);
    }
}

#[global_allocator]
static ALLOCATOR: Observed = Observed;

include!(env!("VIVE_SET_CONTROLS"));

#[no_mangle]
pub extern "C" fn rust_set_inserts(n: u64, salt: u64, reserve: u64, out: &mut u64) -> bool {
    let mut table = std::collections::HashSet::with_capacity(reserve as usize);
    for i in 0..n {
        table.insert(salt.wrapping_add(i));
    }
    *out = (0..n).fold(7, |h, i| digest_word(h, *table.get(&salt.wrapping_add(i)).unwrap() ^ 90));
    true
}
