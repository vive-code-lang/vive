extern "C" {
    fn slice_clock_elapsed(reset:u64, result:&mut u64)->bool;
    fn slice_clock_begin(mark:u64)->bool;
    fn slice_clock_end(mark:u64)->bool;
}
fn fold(words: impl DoubleEndedIterator<Item = u64>, length: usize) -> u64 {
    words.rev().fold(length as u64, |digest, word| digest.wrapping_mul(33).wrapping_add(word))
}

#[cfg(words)]
#[no_mangle]
pub extern "C" fn vive_clone_cost(n: usize, first: usize, stop: usize, copies: usize,
                                  one: u64, out: &mut u64) -> bool {
    if n==usize::MAX { return unsafe{slice_clock_elapsed(first as u64,out)}; }
    let source: Vec<u64> = (7..7 + n as u64).collect();
    let Some(view) = source.get(first..stop) else { return false };
    let copies = if one != 0 { 1 } else { copies };
    if view.len().checked_mul(copies).is_none() { return false; }
    unsafe {slice_clock_begin(0);}
    let destination = view.repeat(copies);
    unsafe {slice_clock_end(0);}
    drop(source);
    *out = fold(destination.iter().copied(), destination.len());
    true
}

#[cfg(not(words))]
#[no_mangle]
pub extern "C" fn vive_clone_cost(n: usize, first: usize, stop: usize, extend: u64,
                                  prefix: usize, limit: usize, retry: u64, report: u64,
                                  out: &mut u64) -> bool {
    fn boxed(i: u64) -> Box<[u64]> { Box::new([i, i ^ 90]) }
    if n==usize::MAX { return unsafe{slice_clock_elapsed(first as u64,out)}; }
    let source: Vec<_> = (0..n as u64).map(boxed).collect();
    let Some(view) = source.get(first..stop) else { return false };
    if retry != 0 { return false; }
    let mut destination: Vec<_> = (64..64 + if extend != 0 { prefix as u64 } else { 0 }).map(boxed).collect();
    destination.reserve_exact(view.len());
    let count = view.len().min(limit);
    unsafe {slice_clock_begin(0);}
    destination.extend_from_slice(&view[..count]);
    unsafe {slice_clock_end(0);}
    drop(source);
    let length = destination.len();
    *out = match report {
        0 => fold(destination.into_iter().map(|owner| owner[0]), length),
        1 => length as u64,
        _ => count as u64,
    };
    true
}
