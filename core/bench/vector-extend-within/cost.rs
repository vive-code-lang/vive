#[cfg(owned)]
type Item = Box<[u64]>;
#[cfg(not(owned))]
type Item = u64;

#[cfg(clock)]
extern "C" { fn within_start(); fn within_stop(); }

trait Payload {
    fn make(i: u64) -> Self;
    fn tag(&self) -> u64;
}
impl Payload for u64 {
    fn make(i: u64) -> Self { i }
    fn tag(&self) -> u64 { *self }
}
impl Payload for Box<[u64]> {
    fn make(i: u64) -> Self { vec![i, i * 257 + 19].into_boxed_slice() }
    fn tag(&self) -> u64 {
        assert_eq!(self[1], self[0] * 257 + 19);
        self[0]
    }
}

#[inline(never)]
#[no_mangle]
fn within_work(v: &mut Vec<Item>, first: usize, stop: usize) {
    v.extend_from_within(first..stop);
}

#[no_mangle]
pub unsafe extern "C" fn vive_within(out: *mut u64, bytes: usize, n: usize, cap: usize,
                                     first: usize, stop: usize, result: *mut u64) -> bool {
    let mut v = Vec::with_capacity(cap);
    v.extend((0..n).map(|i| Item::make(i as u64)));
    #[cfg(clock)]
    within_start();
    within_work(&mut v, first, stop);
    #[cfg(clock)]
    within_stop();
    let dest = std::slice::from_raw_parts_mut(out, bytes / 8);
    let len = v.len();
    for i in (0..len).rev() { dest[i] = v.pop().unwrap().tag(); }
    result.write(len as u64);
    true
}
