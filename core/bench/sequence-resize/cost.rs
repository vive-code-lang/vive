use std::slice;

#[cfg(vive_clock)]
extern "C" {
    fn resize_clock_start();
    fn resize_clock_stop();
}

#[cfg(ring)]
type Sequence = std::collections::VecDeque<Item>;
#[cfg(not(ring))]
type Sequence = Vec<Item>;
#[cfg(owned)]
type Item = Box<[u64]>;
#[cfg(not(owned))]
type Item = u64;

trait Payload {
    fn make(value: u64) -> Self;
    fn value(&self) -> u64;
}
impl Payload for u64 {
    fn make(value: u64) -> Self { value }
    fn value(&self) -> u64 { *self }
}
impl Payload for Box<[u64]> {
    fn make(value: u64) -> Self { vec![value, value ^ 90].into_boxed_slice() }
    fn value(&self) -> u64 {
        assert_eq!(self[0] ^ self[1], 90);
        self[0]
    }
}

#[no_mangle]
#[inline(never)]
fn resize_work(seq: &mut Sequence, target: usize, method: u64) -> u64 {
    let mut calls = 0;
    if method == 0 {
        seq.resize(target, Item::make(60000));
    } else {
        seq.resize_with(target, || {
            calls += 1;
            Item::make(50000 + calls)
        });
    }
    calls
}

#[no_mangle]
pub unsafe extern "C" fn vive_resize(out: *mut u64, bytes: usize, n: usize, cap: usize,
                                      pivot: usize, target: usize, _: u64, method: u64,
                                      result: *mut u64) -> bool {
    let mut seq = Sequence::with_capacity(cap);
    #[cfg(ring)]
    {
        for i in (0..pivot).rev() { seq.push_front(Item::make(i as u64)); }
        for i in pivot..n { seq.push_back(Item::make(i as u64)); }
    }
    #[cfg(not(ring))]
    {
        assert_eq!(pivot, 0);
        seq.extend((0..n).map(|i| Item::make(i as u64)));
    }
    #[cfg(vive_clock)]
    resize_clock_start();
    let calls = resize_work(&mut seq, target, method);
    #[cfg(vive_clock)]
    resize_clock_stop();
    let len = seq.len();
    let dest = slice::from_raw_parts_mut(out, bytes / 8);
    for i in (0..len).rev() {
        #[cfg(ring)]
        let item = seq.pop_back().unwrap();
        #[cfg(not(ring))]
        let item = seq.pop().unwrap();
        dest[i] = item.value();
    }
    result.write((len as u64) << 32 | calls << 3 | 1);
    true
}
