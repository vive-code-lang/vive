// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::alloc::{GlobalAlloc,Layout,System};
use std::hint::black_box;
use std::sync::atomic::{AtomicBool,AtomicUsize,Ordering};
use std::time::Instant;
extern "C" { fn defra_cpu_ns()->u64; fn defra_collect_begin(); fn defra_collect_end(); }

#[derive(Clone,PartialEq)] enum OrderDirection { Asc, Desc }
#[derive(Clone)] struct Term { fields:Vec<String>,direction:OrderDirection }
#[derive(Clone)] pub struct OrderBy { conditions:Vec<Term> }
impl OrderBy { fn is_empty(&self)->bool { self.conditions.is_empty() } }
mod schema { pub struct IndexedFieldDescription { pub name:String,pub descending:bool } }
pub struct IndexDescription { fields:Vec<schema::IndexedFieldDescription> }
#[derive(PartialEq)] enum FilterOp { Eq }
enum ConditionValue { Single(i64) }
struct FieldCondition { field_name:String,op:FilterOp,array_op:Option<FilterOp>,json_path:Option<String>,value:ConditionValue }
pub struct Filter(Vec<FieldCondition>);
// Both entries receive the same already parsed field conditions. Filter parsing is outside this study.
fn extract_field_conditions(f:&Filter)->&[FieldCondition] { &f.0 }

mod original { use super::*; include!("original.rs"); }
mod streamed { use super::*; include!("streamed.rs"); }

struct Alloc;
static WATCH:AtomicBool=AtomicBool::new(false);
static CALLS:AtomicUsize=AtomicUsize::new(0);
static BYTES:AtomicUsize=AtomicUsize::new(0);
unsafe impl GlobalAlloc for Alloc {
    unsafe fn alloc(&self,l:Layout)->*mut u8 {
        if WATCH.load(Ordering::Relaxed) {
            CALLS.fetch_add(1,Ordering::Relaxed); BYTES.fetch_add(l.size(),Ordering::Relaxed);
        }
        System.alloc(l)
    }
    unsafe fn dealloc(&self,p:*mut u8,l:Layout) { System.dealloc(p,l) }
}
#[global_allocator] static ALLOC:Alloc=Alloc;
fn main() {
    let args:Vec<_>=std::env::args().collect();
    let calls:usize=args[2].parse().unwrap();
    let originals=args[1]=="original";
    let index=IndexDescription { fields:vec![
        schema::IndexedFieldDescription{name:"value".into(),descending:false},
        schema::IndexedFieldDescription{name:"tie".into(),descending:true}] };
    let filter=Filter(vec![FieldCondition{field_name:"fixed".into(),op:FilterOp::Eq,
        array_op:None,json_path:None,value:ConditionValue::Single(1)}]);
    let make=|pairs:&[(&str,bool)]|OrderBy{conditions:pairs.iter().map(|(name,desc)|Term{
        fields:vec![(*name).to_owned()], direction:if *desc {OrderDirection::Desc} else {OrderDirection::Asc}
    }).collect()};
    let rows=[make(&[("fixed",false)]),make(&[("fixed",false),("value",true)]),
        make(&[("fixed",false),("value",true),("fixed",false),("tie",true)])];
    let expect=[(0,false),(2,true),(3,true)];
    let call=|i:usize| {
        let order=black_box(&rows[i%3]);
        if originals {original::filtered_index_order_prefix(order,black_box(&index),black_box(&filter))}
        else {streamed::order_prefix(order,black_box(&index),black_box(&filter.0))}
    };
    for i in 0..3 {assert_eq!(call(i),expect[i]);}
    let cpu=unsafe{defra_cpu_ns()}; let start=Instant::now(); unsafe{defra_collect_begin()};
    let mut checksum=0;
    for i in 0..calls { let (p,r)=call(i); checksum+=black_box(p+usize::from(r)); }
    unsafe{defra_collect_end()}; let elapsed=start.elapsed().as_nanos(); let cpu_ns=unsafe{defra_cpu_ns()}-cpu;
    assert_eq!(checksum,(0..calls).map(|i|expect[i%3].0+usize::from(expect[i%3].1)).sum::<usize>());
    WATCH.store(true,Ordering::Relaxed);
    for i in 0..calls {black_box(call(i));}
    WATCH.store(false,Ordering::Relaxed);
    println!("{elapsed} {cpu_ns} {checksum} {} {}",CALLS.load(Ordering::Relaxed),BYTES.load(Ordering::Relaxed));
}
