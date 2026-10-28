use std::collections::BinaryHeap;
use std::io::{self,BufRead};

fn trace(n:u64,shape:u64,limit:u64,mode:u64)->u64 {
    let mut heap=BinaryHeap::<Box<[u64]>>::with_capacity(n as usize+2);
    for i in 0..n {
        let id=match shape {0=>i,1=>n-i-1,_ if i&1==0=>i/2,_=>n-i/2-1};
        heap.push(Box::from([id,id^90]));
    }
    let mut h=7u64;
    let mut mix=|x:u64| h=h.wrapping_mul(33).wrapping_add(x);
    let data=heap.as_slice().as_ptr();
    mix(heap.capacity() as u64);
    mix(heap.len() as u64);
    let mut drain=heap.drain();
    let mut step=0;
    loop {
        mix(drain.len() as u64);
        if drain.len()==0 {
            assert!(drain.next().is_none() && drain.next_back().is_none());
            break;
        }
        if step==limit {break;}
        let back=(mode&1)^(if mode>=2 {step&1} else {0});
        let item=if back==0 {drain.next()} else {drain.next_back()};
        mix(item.unwrap()[0]);
        step+=1;
    }
    drop(drain);
    assert_eq!(data,heap.as_slice().as_ptr());
    mix(heap.capacity() as u64);
    mix(heap.len() as u64);
    heap.push(Box::from([n,n^90]));
    assert_eq!(data,heap.as_slice().as_ptr());
    mix(heap.capacity() as u64);
    mix(heap.len() as u64);
    mix(heap.pop().unwrap()[0]);
    h
}

fn main() {
    let held=std::env::args().nth(1).as_deref()==Some("--held");
    for line in io::stdin().lock().lines() {
        let v:Vec<u64>=line.unwrap().split_whitespace().map(|x|x.parse().unwrap()).collect();
        if held {
            let mut q=BinaryHeap::<Box<[u64]>>::with_capacity(2);
            q.push(Box::from([v[0],v[0]^90]));
            let mut d=q.drain();
            let x=if v[2]==0 {d.next()} else {d.next_back()}.unwrap();
            drop(d);
            q.push(Box::from([v[1],v[1]^90]));
            let b=q.pop().unwrap();
            println!("{}",(7u64*33).wrapping_add(b[0]).wrapping_mul(33).wrapping_add(x[0]));
        } else {
            println!("{}",trace(v[0],v[1],v[2],v[3]));
        }
    }
}
