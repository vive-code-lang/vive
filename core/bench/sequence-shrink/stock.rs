use std::collections::{BinaryHeap, VecDeque};
use std::io::{self, BufRead};

fn fold(h:u64, v:u64)->u64 { h.wrapping_mul(33).wrapping_add(v) }

macro_rules! trace {
    ($table:expr, $put:expr, $pop:expr, $n:expr, $front:expr, $bound:expr, $fit:expr) => {{
        let mut table = $table;
        for tag in 0..$n {
            let owner:Box<[u64]>=Box::from([tag,tag^90]);
            ($put)(&mut table,owner,tag<$front);
        }
        let before=table.capacity();
        if $fit { table.shrink_to_fit(); } else { table.shrink_to($bound); }
        let cap=table.capacity();
        let valid=if !$fit && $bound>before { cap==before }
                  else { cap>=if $fit {$n as usize} else {($n as usize).max($bound)} };
        let mut h=fold(fold(7,1),valid as u64);
        while let Some(owner)=($pop)(&mut table) { h=fold(h,owner[0]); }
        h
    }};
}
fn main() {
    for line in io::stdin().lock().lines() {
        let row:Vec<u64>=line.unwrap().split_whitespace().map(|v|v.parse().unwrap()).collect();
        let [kind,r,n,front,bound,fit]=row[..] else { unreachable!() };
        let cap=r as usize;let b=bound as usize;
        let h=match kind {
            0=>trace!(Vec::<Box<[u64]>>::with_capacity(cap),|v:&mut Vec<_>,x,_|v.push(x),Vec::pop,n,front,b,fit!=0),
            1=>trace!(BinaryHeap::<Box<[u64]>>::with_capacity(cap),|v:&mut BinaryHeap<_>,x,_|v.push(x),BinaryHeap::pop,n,front,b,fit!=0),
            2=>trace!(VecDeque::<Box<[u64]>>::with_capacity(cap),|v:&mut VecDeque<_>,x,f|if f{v.push_front(x)}else{v.push_back(x)},VecDeque::pop_front,n,front,b,fit!=0),
            _=>unreachable!(),
        };
        println!("{h}");
    }
}
