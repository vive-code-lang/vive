#[cfg(owner)]
type Element=Box<[u64]>;
#[cfg(not(owner))]
type Element=u64;

#[cfg(owner)]
fn make(v:u64)->Element { Box::from([v,v^90]) }
#[cfg(not(owner))]
fn make(v:u64)->Element { v }

pub struct Fixture(Vec<Element>);

#[no_mangle]
pub extern "C" fn state_make(n:u64,_mode:u64)->*mut Fixture {
    let data=(0..n).map(|i|make(i.wrapping_mul(33).wrapping_add(7))).collect();
    Box::into_raw(Box::new(Fixture(data)))
}

fn fold_chunks<'a>(chunks: impl Iterator<Item = &'a [Element]>) -> u64 {
    chunks.fold(7u64, |h, part| h.wrapping_mul(33).wrapping_add(part.len() as u64))
}

fn alternate<'a>(mut chunks: impl DoubleEndedIterator<Item = &'a [Element]>) -> u64 {
    let mut h = 7u64;
    let mut back = false;
    loop {
        let part = if back { chunks.next_back() } else { chunks.next() };
        let Some(part) = part else { return h };
        h = h.wrapping_mul(33).wrapping_add(part.len() as u64);
        back = !back;
    }
}

#[no_mangle]
pub extern "C" fn state_query(f: &Fixture, mode: u64, result: &mut u64) -> bool {
    let data = &f.0[..];
    let mask = if mode == 2 { 0 } else { 7 };
    let mut calls = 0;
    let predicate = |item: &Element| {
        let hit = *item == data[0] || (mask != 0 && calls & mask == mask);
        calls += 1;
        hit
    };
    let h = match mode {
        0 | 1 => fold_chunks(data.splitn(mode as usize, predicate)),
        2 | 3 => fold_chunks(data.split(predicate)),
        4 => fold_chunks(data.rsplit(predicate)),
        5 => alternate(data.rsplit(predicate)),
        6 => fold_chunks(data.splitn(4, predicate)),
        7 => fold_chunks(data.rsplitn(4, predicate)),
        _ => unreachable!(),
    };
    *result = h.wrapping_mul(33).wrapping_add(calls);
    true
}

#[no_mangle]
pub unsafe extern "C" fn state_drop(f:*mut Fixture) {
    // The common benchmark driver returns exactly state_make's pointer once.
    drop(unsafe {Box::from_raw(f)});
}
