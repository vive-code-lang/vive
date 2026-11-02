use regolith::MergeOperator;
use std::alloc::{GlobalAlloc,Layout,System};
use std::hint::black_box;
use std::sync::atomic::{AtomicUsize,Ordering};
use storage::merge::{vector,DefraMergeOperator};

struct Counter;
static COUNT:AtomicUsize=AtomicUsize::new(0);
static BYTES:AtomicUsize=AtomicUsize::new(0);
#[global_allocator] static ALLOC:Counter=Counter;
unsafe impl GlobalAlloc for Counter {
    unsafe fn alloc(&self,layout:Layout)->*mut u8 {
        COUNT.fetch_add(1,Ordering::Relaxed);BYTES.fetch_add(layout.size(),Ordering::Relaxed);System.alloc(layout)
    }
    unsafe fn dealloc(&self,ptr:*mut u8,layout:Layout){System.dealloc(ptr,layout)}
    unsafe fn realloc(&self,ptr:*mut u8,layout:Layout,new_size:usize)->*mut u8 {
        COUNT.fetch_add(1,Ordering::Relaxed);BYTES.fetch_add(new_size,Ordering::Relaxed);System.realloc(ptr,layout,new_size)
    }
}
fn main(){
    let op=DefraMergeOperator;
    for n in [1,4,16,64,256,1024] {
        let mut left=vector::links(0,7);left.truncate(left.len()-12);left.resize(left.len()+n*12,3);
        let right=vector::links(5,11);
        for call in ["touch","fold"] {
            let count=COUNT.load(Ordering::Relaxed);let bytes=BYTES.load(Ordering::Relaxed);
            if call=="touch"{black_box(op.touches(b"key",black_box(&left),black_box(&[0])));}
            else {black_box(op.partial_merge(b"key",black_box(&left),&right));}
            let allocations=COUNT.load(Ordering::Relaxed)-count;let allocated=BYTES.load(Ordering::Relaxed)-bytes;
            println!("{n} {call} {allocations} {allocated}");
        }
    }
}
