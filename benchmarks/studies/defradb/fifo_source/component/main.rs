#[path = "doc.rs"]
mod doc;
#[path = "api.rs"]
mod native;
#[path = "native_doc_queue_provider.rs"]
mod provider;

use doc::Doc;
use native::{Call, DocQueue};
use serde_json::json;
use std::collections::VecDeque;
use std::ffi::c_void;
use std::time::Instant;

unsafe extern "C" {
    fn cpp_window(data: *const c_void, n: usize, width: usize) -> u64;
}

fn row(i: usize) -> Doc {
    let mut row = Doc::new(4);
    row.set_doc_id(format!("row-{i:08x}"));
    row.set(1, json!(i));
    row.set(2, json!([i ^ 90, i.wrapping_mul(33)]));
    row.set(3, json!("bounded scan"));
    row.stored_field_count = 4;
    row
}

fn observe(row: &Doc, mut h: u64) -> u64 {
    for &b in row.doc_id().unwrap().as_bytes() { h = h.wrapping_mul(33).wrapping_add(b.into()); }
    let i = row.get(1).unwrap().as_u64().unwrap();
    let nested = row.get(2).unwrap().as_array().unwrap();
    for w in [i, nested[0].as_u64().unwrap(), nested[1].as_u64().unwrap(), row.stored_field_count as u64] {
        h = h.wrapping_mul(33).wrapping_add(w);
    }
    h
}

#[no_mangle]
pub unsafe extern "C" fn clone_doc(out: *mut c_void, source: *const c_void) {
    unsafe { out.cast::<Doc>().write((&*source.cast::<Doc>()).deep_clone()); }
}

#[no_mangle]
pub unsafe extern "C" fn observe_doc(row: *const c_void, h: u64) -> u64 {
    observe(unsafe { &*row.cast::<Doc>() }, h)
}

fn rust_window(rows: &[Doc], width: usize) -> u64 {
    let mut queue = VecDeque::new();
    for source in rows {
        queue.push_back(source.deep_clone());
        if queue.len() > width { queue.pop_front(); }
    }
    let earlier = queue.len() >= width;
    if earlier { queue.pop_front(); }
    let mut h = 7 + u64::from(earlier);
    while let Some(row) = queue.pop_front() { h = observe(&row, h); }
    h
}

fn success<T, E, I>(call: Call<T, E, I>) -> T {
    match call { Call::Success(value) => value, _ => std::process::abort() }
}

fn vive_window<const FUSED: bool>(rows: &[Doc], width: usize) -> u64 {
    let (mut queue,) = success(DocQueue::empty());
    for source in rows {
        let row = source.deep_clone();
        if FUSED {
            success(queue.push_back_window(row, width as u64));
        } else {
            success(queue.push_back(row));
            if success(queue.len()).0 > width as u64 { success(queue.pop_front()); }
        }
    }
    let earlier = success(queue.len()).0 >= width as u64;
    if earlier { success(queue.pop_front()); }
    let mut h = 7 + u64::from(earlier);
    loop {
        match queue.pop_front() {
            Call::Success((row,)) => h = observe(&row, h),
            Call::Refused(()) => return h,
            Call::NoTransfer(()) => std::process::abort(),
        }
    }
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let n = args[1].parse().unwrap();
    let width = args[2].parse().unwrap();
    let repeats: u64 = args[3].parse().unwrap();
    assert!(width > 0);
    let rows: Vec<_> = (0..n).map(row).collect();
    let run: fn(&[Doc], usize) -> u64 = match args[0].as_str() {
        "rust" => rust_window,
        "cpp" => |rows, width| unsafe { cpp_window(rows.as_ptr().cast(), rows.len(), width) },
        "composed" => vive_window::<false>,
        "window" => vive_window::<true>,
        other => panic!("unknown arm {other}"),
    };
    let start = Instant::now();
    let mut h = 0u64;
    for _ in 0..repeats { h = h.wrapping_add(run(std::hint::black_box(&rows), width)); }
    println!("{} {h}", start.elapsed().as_nanos());
}
