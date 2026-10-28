#[cfg(owner)]
type Cell = Box<[u64]>;
#[cfg(not(owner))]
type Cell = u64;

#[cfg(owner)]
fn make(v: u64) -> Cell { Box::from([v, v^90]) }
#[cfg(not(owner))]
fn make(v: u64) -> Cell { v }

pub struct Fixture {
    data: Vec<Cell>,
    pattern: Vec<Cell>,
}

#[no_mangle]
pub extern "C" fn state_make(n: u64, mode: u64) -> *mut Fixture {
    let (k, base) = match mode {
        1 => (1, n.wrapping_sub(1)),
        2 | 4 | 5 => (n/2, 0),
        3 => (n/2, n-n/2),
        _ => (0, 0),
    };
    let value = |i: u64| i.wrapping_mul(33).wrapping_add(7);
    let data = (0..n).map(|i| make(if mode == 7 && i+1 == n { 0 } else { value(i) })).collect();
    let pattern = (0..k).map(|i| {
        let mut v = value(base.wrapping_add(i));
        if mode == 4 && i+1 == k { v ^= 1024; }
        make(v)
    }).collect();
    Box::into_raw(Box::new(Fixture{data, pattern}))
}

#[no_mangle]
pub extern "C" fn state_query(s: &Fixture, mode: u64, result: &mut u64) -> bool {
    *result = match mode {
        0 => 7,
        1 => 13 + s.data.contains(&s.pattern[0]) as u64,
        2 | 4 => 13 + s.data.starts_with(&s.pattern) as u64,
        3 => 13 + s.data.ends_with(&s.pattern) as u64,
        5 => s.data.strip_prefix(&s.pattern[..]).map_or(47, |r| 97+r.len() as u64),
        6 | 7 => 13 + s.data.is_sorted() as u64,
        _ => unreachable!(),
    };
    true
}

#[no_mangle]
pub unsafe extern "C" fn state_drop(s: *mut Fixture) {
    // The common driver returns exactly the pointer from state_make, once.
    drop(unsafe { Box::from_raw(s) });
}
