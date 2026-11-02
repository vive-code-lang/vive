// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod binding { include!("binding.rs"); }
use binding::IndexRanker;
use std::hint::black_box;
use std::time::Instant;
extern "C" { fn defra_cpu_ns()->u64; fn defra_collect_begin(); fn defra_collect_end(); }

const CASES: [[(usize,u32,Option<u64>);2];4] = [
    [(2,17,Some(0)),(3,31,Some(u64::MAX))],
    [(2,17,Some(0)),(3,31,None)],
    [(2,17,Some(0)),(3,31,Some(0))],
    [(2,17,Some(0)),(3,17,Some(0))],
];
fn observe(i:usize)->IndexRanker {
    let mut state=IndexRanker::new();
    for &(ordinal,score,count) in black_box(&CASES[i&3]) { state.observe(ordinal,score,count) }
    state
}
fn main() {
    let args: Vec<_>=std::env::args().collect();
    let calls:usize=args[2].parse().unwrap();
    let expected=[2,3,3,2];
    for (i,&want) in expected.iter().enumerate() { assert_eq!(observe(i).finish(),Some(want)); }
    assert_eq!(IndexRanker::new().finish(),None);
    let finish=args[1]=="finish";
    let prepared=if finish {(0..calls).map(observe).collect::<Vec<_>>()} else {vec![]};
    let mut prepared=prepared.into_iter();
    let start=Instant::now();
    let cpu=unsafe{defra_cpu_ns()};
    unsafe{defra_collect_begin()};
    let mut checksum=0usize;
    for i in 0..calls {
        let state=if finish {prepared.next().unwrap()} else {observe(i)};
        checksum+=black_box(state.finish().unwrap());
    }
    unsafe{defra_collect_end()};
    let ticks=unsafe{defra_cpu_ns()}-cpu;
    let elapsed=start.elapsed().as_nanos();
    assert_eq!(checksum,(0..calls).map(|i|expected[i&3]).sum::<usize>());
    println!("{elapsed} {ticks} {checksum}");
}
