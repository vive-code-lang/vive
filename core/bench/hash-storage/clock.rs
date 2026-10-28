use std::collections::{HashMap,HashSet};

fn run<T>(n: usize, mode: u64, mut table:T, put:impl Fn(&mut T,u64), len:impl Fn(&T)->usize,
          clear:impl Fn(&mut T), cap:impl Fn(&T)->usize) -> u64 {
    let (first,next) = match mode { 2 => (n,n), 3 => (n>>4,n>>4), 4 => (0,0), _ => (n,0) };
    for i in 0..first { put(&mut table,i as u64); }
    let mut h=7u64.wrapping_mul(33).wrapping_add(len(&table) as u64);
    if mode!=0 { clear(&mut table); }
    h=h.wrapping_mul(33).wrapping_add(len(&table) as u64);
    for i in 0..next { put(&mut table,i as u64); }
    h=h.wrapping_mul(33).wrapping_add(len(&table) as u64);
    h.wrapping_mul(33).wrapping_add(u64::from(cap(&table)>=n))
}

fn payload(i:u64)->Box<[u64]> { Box::from([i,i^90]) }

#[no_mangle]
pub extern "C" fn run_map_word(n:u64,m:u64,out:&mut u64)->bool {
    *out=run(n as usize,m,HashMap::with_capacity(n as usize),|t,i|{t.insert(i,i^90);},
             HashMap::len,HashMap::clear,HashMap::capacity);true
}
#[no_mangle]
pub extern "C" fn run_set_word(n:u64,m:u64,out:&mut u64)->bool {
    *out=run(n as usize,m,HashSet::with_capacity(n as usize),|t,i|{t.insert(i);},
             HashSet::len,HashSet::clear,HashSet::capacity);true
}
#[no_mangle]
pub extern "C" fn run_map_owner(n:u64,m:u64,out:&mut u64)->bool {
    *out=run(n as usize,m,HashMap::with_capacity(n as usize),|t,i|{t.insert(i,payload(i));},
             HashMap::len,HashMap::clear,HashMap::capacity);true
}
#[no_mangle]
pub extern "C" fn run_set_owner(n:u64,m:u64,out:&mut u64)->bool {
    *out=run(n as usize,m,HashSet::with_capacity(n as usize),|t,i|{t.insert(payload(i));},
             HashSet::len,HashSet::clear,HashSet::capacity);true
}
