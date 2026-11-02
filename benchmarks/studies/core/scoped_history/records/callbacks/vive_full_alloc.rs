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
use storage::vector::{Node,NodeId,encode_node};
fn main(){
    let op=DefraMergeOperator;
    for top in [1,16,64]{
        let mut node=Node::new(NodeId(7),vec![0.25,0.75],top);node.layers[top]=vec![NodeId(7),NodeId(4),NodeId(4)];
        let base=encode_node(&node);
        for n in [0,1,4,16,64,256] {
            let mut operand=vector::links(0,0);operand.truncate(operand.len()-12);
            for i in 0..n {
                operand.extend_from_slice(&(if i%2==0{0u32}else{top as u32}).to_be_bytes());
                operand.extend_from_slice(&(i as u64*53+7).to_be_bytes());
            }
            let count=COUNT.load(Ordering::Relaxed);let bytes=BYTES.load(Ordering::Relaxed);
            let result=op.full_merge(b"n",Some(black_box(&base)),&[black_box(&operand)]);
            let a=COUNT.load(Ordering::Relaxed)-count;let b=BYTES.load(Ordering::Relaxed)-bytes;
            println!("{top} {n} {a} {b} {:?}",result.as_ref().map(Vec::len));black_box(result);
        }
    }
}
