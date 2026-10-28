use std::collections::HashSet;
use std::hash::Hash;

fn run<T: Hash + Eq>(n: u64, mode: u64, make: impl Fn(u64) -> T) -> u64 {
    let reserve = if mode == 6 { n } else { 2*n };
    let mut set = HashSet::with_capacity(reserve as usize);
    for i in 0..n {
        set.insert(make(2*i));
    }
    let mut h = 7u64;
    if mode != 0 {
        for i in 0..n {
            let id = match mode {
                1 => 2*i,
                2 => 2*(i.wrapping_mul(4099) & (n-1)),
                4 => 2*i+(i&1),
                5 => 0,
                _ => 2*i+1,
            };
            let old = set.replace(make(id));
            h = h.wrapping_mul(33).wrapping_add(old.is_some() as u64);
        }
    }
    h.wrapping_mul(33).wrapping_add(set.len() as u64)
}

#[no_mangle]
pub extern "C" fn run_replace_word(n: u64, mode: u64, result: &mut u64) -> bool {
    *result = run(n,mode,|i| i);
    true
}

#[no_mangle]
pub extern "C" fn run_replace_owner(n: u64, mode: u64, result: &mut u64) -> bool {
    *result = run(n,mode,|i| Box::<[u64]>::from([i,i^90]));
    true
}
