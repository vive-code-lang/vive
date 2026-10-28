use std::collections::{HashMap, HashSet};

fn run<T>(n: usize, mode: u64, make: impl Fn(usize) -> T, put: impl Fn(&mut T,u64),
          remove: impl Fn(&mut T,u64), len: impl Fn(&T)->usize, cap: impl Fn(&T)->usize,
          reserve: impl Fn(&mut T,usize), shrink: impl Fn(&mut T,usize), fit: impl Fn(&mut T)) -> u64 {
    let mut t=make(match mode { 1=>0, 3|4=>4*n, _=>n });
    if mode==1 { reserve(&mut t,n); }
    for i in 0..n { put(&mut t,i as u64); }
    if (2..=4).contains(&mode) { for i in (0..n).step_by(2) { remove(&mut t,i as u64); } }
    let live=len(&t);
    let mut expected=live;
    match mode {
        2=>{ reserve(&mut t,2*n); expected+=2*n },
        3=>fit(&mut t),
        4=>{ shrink(&mut t,n); expected=n },
        5=>reserve(&mut t,0),
        6=>shrink(&mut t,usize::MAX),
        _=>(),
    }
    [live as u64,(cap(&t)>=expected) as u64,len(&t) as u64].into_iter()
        .fold(7u64,|h,x|h.wrapping_mul(33).wrapping_add(x))
}

fn payload(i:u64)->Box<[u64]> { Box::from([i,i^90]) }

macro_rules! map {
    ($name:ident, $value:expr) => {
        #[no_mangle]
        pub extern "C" fn $name(n:u64,m:u64,result:&mut u64)->bool {
            *result=run(n as usize,m,HashMap::with_capacity,|t,i|{t.insert(i,($value)(i));},
                        |t,i|{t.remove(&i);},HashMap::len,HashMap::capacity,HashMap::reserve,
                        HashMap::shrink_to,HashMap::shrink_to_fit);
            true
        }
    };
}
macro_rules! set {
    ($name:ident, $value:expr) => {
        #[no_mangle]
        pub extern "C" fn $name(n:u64,m:u64,result:&mut u64)->bool {
            *result=run(n as usize,m,HashSet::with_capacity,|t,i|{t.insert(($value)(i));},
                        |t,i|{t.remove(&($value)(i));},HashSet::len,HashSet::capacity,HashSet::reserve,
                        HashSet::shrink_to,HashSet::shrink_to_fit);
            true
        }
    };
}
map!(run_map_word, |i| i^90);
map!(run_map_owner, payload);
set!(run_set_word, |i| i);
set!(run_set_owner, payload);
