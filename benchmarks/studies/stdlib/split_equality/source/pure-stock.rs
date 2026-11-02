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

#[no_mangle]
pub extern "C" fn state_query(f: &Fixture, mode: u64, result: &mut u64) -> bool {
    if mode != 2 { return false; }
    let data = &f.0[..];
    let Some(needle) = data.first() else {
        *result = 7 * 33 * 33;
        return true;
    };
    #[cfg(count_calls)]
    let mut calls = 0u64;
    let h = fold_chunks(data.split(|item| {
        #[cfg(count_calls)]
        { calls += 1; }
        item == needle
    }));
    #[cfg(not(count_calls))]
    let calls = data.len() as u64;
    *result = h.wrapping_mul(33).wrapping_add(calls);
    true
}

#[no_mangle]
pub unsafe extern "C" fn state_drop(f:*mut Fixture) {
    // The common benchmark driver returns exactly state_make's pointer once.
    drop(unsafe {Box::from_raw(f)});
}
