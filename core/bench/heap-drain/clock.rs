use std::collections::BinaryHeap;

fn run<T:Ord>(n:usize,mode:u64,make:impl Fn(u64)->T,read:impl Fn(&T)->u64)->u64 {
    let mut heap=BinaryHeap::with_capacity(n);
    for i in 0..n { heap.push(make((n-i) as u64)); }
    let mut h=7u64;
    if mode!=0 {
        let limit=match mode {4=>0,5=>n.min(16),6=>n/2,_=>n};
        let mut drain=heap.drain();
        for i in 0..limit {
            let back=mode==2 || (mode!=1 && i&1!=0);
            let x=if back {drain.next_back()} else {drain.next()}.unwrap();
            h=h.wrapping_mul(33).wrapping_add(read(&x));
        }
        drop(drain);
        if mode==7 {
            for i in 0..n/2 { heap.push(make((n/2-i) as u64)); }
        }
    }
    h.wrapping_mul(33).wrapping_add(heap.len() as u64)
}

#[no_mangle]
pub extern "C" fn run_drain_word(n:u64,mode:u64,result:&mut u64)->bool {
    *result=run(n as usize,mode,|v|v,|v|*v); true
}

#[no_mangle]
pub extern "C" fn run_drain_owner(n:u64,mode:u64,result:&mut u64)->bool {
    *result=run(n as usize,mode,|v|Box::<[u64]>::from([v,v^90]),|x|x[0]); true
}
