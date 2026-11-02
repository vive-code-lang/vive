use query::mapper::Filter;
use query::planner::index_selection::{select_best_index_with_estimates, IndexEstimates};
use schema::IndexDescription;
use serde_json::json;
use std::alloc::{GlobalAlloc, Layout, System};
use std::hint::black_box;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

struct Count;
static ALLOCS: AtomicU64 = AtomicU64::new(0);
static REALLOCS: AtomicU64 = AtomicU64::new(0);
static BYTES: AtomicU64 = AtomicU64::new(0);

unsafe impl GlobalAlloc for Count {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOCS.fetch_add(1, Relaxed);
        BYTES.fetch_add(layout.size() as u64, Relaxed);
        unsafe { System.alloc(layout) }
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        ALLOCS.fetch_add(1, Relaxed);
        BYTES.fetch_add(layout.size() as u64, Relaxed);
        unsafe { System.alloc_zeroed(layout) }
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        REALLOCS.fetch_add(1, Relaxed);
        BYTES.fetch_add(size as u64, Relaxed);
        unsafe { System.realloc(ptr, layout, size) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }
}
#[global_allocator]
static GLOBAL: Count = Count;

fn counts() -> [u64; 3] {
    [ALLOCS.load(Relaxed), REALLOCS.load(Relaxed), BYTES.load(Relaxed)]
}
fn main() {
    let filters = [
        ("empty", json!({})),
        ("equality", json!({"a":{"_eq":1}})),
        ("compound", json!({"a":{"_eq":1},"b":{"_gte":3,"_lte":6}})),
        ("unmatched", json!({"unused":{"_eq":7}})),
    ];
    println!("indexes,filter,estimates,repeats,ordinal,allocations,reallocations,requested_bytes");
    for count in [0, 1, 5, 16, 64] {
        // Five different real field layouts. Each index has its own declared name.
        let layouts: [&[&str]; 5] = [&["a"], &["a","b"], &["a","b","c"], &["b"], &["c","b"]];
        let indexes: Vec<_> = (0..count).map(|i| {
            layouts[i % layouts.len()].iter().fold(
                IndexDescription::new(format!("index{i}")), |idx, field| idx.with_field(*field, false))
        }).collect();
        for mode in ["missing","complete"] {
            let mut estimates = IndexEstimates::default();
            if mode == "complete" {
                for (i,index) in indexes.iter().enumerate() {
                    estimates.insert(index.name.clone(), (count-i) as u64);
                }
            }
            for (label, value) in &filters {
                let filter = Filter::from_conditions(value.as_object().unwrap().clone());
                let select = || {
                    select_best_index_with_estimates(black_box(&filter),black_box(&indexes),black_box(&estimates))
                        .map(|winner| indexes.iter().position(|i| std::ptr::eq(i,winner)).unwrap() as i64)
                        .unwrap_or(-1)
                };
                let expected = select();
                let before = counts();
                for _ in 0..64 { assert_eq!(black_box(select()),expected); }
                let after = counts();
                let delta = std::array::from_fn::<_,3,_>(|i| after[i] - before[i]);
                println!("{count},{label},{mode},64,{expected},{},{},{}",delta[0],delta[1],delta[2]);
            }
        }
    }
}
