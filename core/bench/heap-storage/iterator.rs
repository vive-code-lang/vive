use std::collections::{binary_heap::Iter, BinaryHeap};
use std::io::{self, BufRead};

struct Observed<'a> {
    iter: Iter<'a, Box<[u64]>>,
    slice: &'a [Box<[u64]>],
}

impl<'a> Clone for Observed<'a> {
    fn clone(&self) -> Self { Self { iter: self.iter.clone(), slice: self.slice } }
}

impl Observed<'_> {
    fn read<const CHECK_SLICE: bool>(&mut self, back: bool) -> u64 {
        let item = if back { self.iter.next_back() } else { self.iter.next() };
        if CHECK_SLICE {
            let expected = if back { self.slice.split_last() } else { self.slice.split_first() };
            if let Some((key, remainder)) = expected {
                self.slice = remainder;
                assert!(std::ptr::eq(item.unwrap(), key));
            } else {
                assert!(item.is_none());
            }
            assert_eq!(self.iter.len(), self.slice.len());
        }
        item.map_or(0, |key| (1 << 63) | key[0] << 16) | self.iter.len() as u64
    }
}

fn trace<const CHECK_SLICE: bool>(n: u64, plan: u64, fork: u64, rank: u64) -> u64 {
    let mut heap = BinaryHeap::with_capacity(n as usize);
    for i in 0..n {
        let id = (i * 37 + 19) & 255;
        heap.push(Box::<[u64]>::from([id, id ^ 90]));
    }
    assert_eq!(heap.is_empty(), n == 0);
    let mut original = Observed { iter: heap.iter(), slice: heap.as_slice() };
    let mut other = None;
    for i in 0..=rank {
        if i == fork { other = Some(original.clone()); }
        let code = plan >> (2 * (i & 31));
        let position = if i >= fork && code & 2 != 0 { other.as_mut().unwrap() } else { &mut original };
        let word = position.read::<CHECK_SLICE>(code & 1 != 0);
        if i == rank { return word; }
    }
    unreachable!()
}

#[no_mangle]
pub extern "C" fn rust_heap_iter(n: u64, plan: u64, fork: u64, rank: u64, result: &mut u64) -> bool {
    *result = trace::<false>(n, plan, fork, rank);
    true
}

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let words: Vec<u64> = line.split_whitespace().map(|v| v.parse().unwrap()).collect();
        println!("{}", trace::<true>(words[0], words[1], words[2], words[3]));
    }
}
