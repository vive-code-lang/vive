use query::mapper::Filter;
use query::planner::index_selection::{select_best_index_with_estimates, IndexEstimates};
use schema::IndexDescription;
use serde_json::json;
use std::{env,hint::black_box,time::Instant};

#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

#[repr(C)]
struct Timespec { seconds: i64, nanoseconds: i64 }
unsafe extern "C" {
    fn clock_gettime(clock: i32,time: *mut Timespec) -> i32;
}
fn thread_ns() -> u64 {
    let mut time=Timespec {seconds:0,nanoseconds:0};
    assert_eq!(unsafe { clock_gettime(3,&mut time) },0);
    (time.seconds as u64)*1_000_000_000 + time.nanoseconds as u64
}
fn main() {
    let args: Vec<_>=env::args().skip(1).collect();
    let n:usize=args[0].parse().unwrap();
    let repeats:u64=args[3].parse().unwrap();
    let layouts: [&[&str];5]=[&["a"],&["a","b"],&["a","b","c"],&["b"],&["c","b"]];
    let indexes:Vec<_>=(0..n).map(|i| layouts[i%5].iter().fold(
        IndexDescription::new(format!("index{i}")),|idx,field|idx.with_field(*field,false))).collect();
    let value=match args[1].as_str() {
        "empty"=>json!({}),
        "equality"=>json!({"a":{"_eq":1}}),
        "compound"=>json!({"a":{"_eq":1},"b":{"_gte":3,"_lte":6}}),
        "unmatched"=>json!({"unused":{"_eq":7}}),
        _=>unreachable!(),
    };
    let filter=Filter::from_conditions(value.as_object().unwrap().clone());
    let mut estimates=IndexEstimates::default();
    if args[2]=="complete" {
        for (i,item) in indexes.iter().enumerate() { estimates.insert(item.name.clone(),(n-i) as u64); }
    }
    let select=|| select_best_index_with_estimates(black_box(&filter),black_box(&indexes),black_box(&estimates));
    let expected=select();
    let ordinal=expected.and_then(|winner|indexes.iter().position(|i|std::ptr::eq(i,winner)))
                        .map(|i|i as i64).unwrap_or(-1);
    let expected_pointer=expected.map(std::ptr::from_ref);
    for _ in 0..32 { black_box(select()); }
    let mut matches=0_u64;
    let start=Instant::now();
    let before=thread_ns();
    for _ in 0..repeats {
        let selected=black_box(select()).map(std::ptr::from_ref);
        matches+=u64::from(selected==expected_pointer);
    }
    let thread=thread_ns()-before;
    let wall=start.elapsed().as_nanos();
    assert_eq!(matches,repeats);
    println!("{ordinal} {matches} {wall} {thread}");
}
