// Copyright 2026 Vive contributors
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//! A standalone example provider. Applications bind their own exact nominal T.
use std::alloc::{Layout, alloc, dealloc};
use std::ffi::c_void;
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};

pub struct Value {
    id: u64,
    text: String,
    items: Vec<u64>,
}

static DROPS: AtomicUsize = AtomicUsize::new(0);

pub fn value(id: u64) -> Value {
    Value { id, text: format!("value-{id}"), items: vec![id, id + 1] }
}

pub fn check(value: &Value, id: u64) {
    assert_eq!(value.id, id);
    assert_eq!(value.text, format!("value-{id}"));
    assert_eq!(value.items, [id, id + 1]);
}

pub fn drop_count() -> usize { DROPS.load(SeqCst) }

impl Drop for Value {
    fn drop(&mut self) { DROPS.fetch_add(1, SeqCst); }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn vive_host_allocate(bytes: usize, alignment: usize) -> *mut c_void {
    let Ok(layout) = Layout::from_size_align(bytes, alignment) else {
        return std::ptr::null_mut();
    };
    unsafe { alloc(layout).cast() }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn vive_host_deallocate(data: *mut c_void, bytes: usize, alignment: usize) {
    let layout = unsafe { Layout::from_size_align_unchecked(bytes, alignment) };
    unsafe { dealloc(data.cast(), layout) };
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn vive_example_drop_value(value: *mut c_void) {
    unsafe { std::ptr::drop_in_place(value.cast::<Value>()) };
}

#[used]
#[unsafe(link_section = ".vive_host_geometry")]
pub static HOST_GEOMETRY: [u64; 2] = [
    std::mem::size_of::<Value>() as u64,
    std::mem::align_of::<Value>() as u64,
];
