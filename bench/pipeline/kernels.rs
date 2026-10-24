#![no_std]

use core::mem::MaybeUninit;
use core::slice::{from_raw_parts, from_raw_parts_mut};

fn index(mut input: &[u8], output: &mut [MaybeUninit<usize>]) -> (u32, usize, usize) {
    let n = input.len();
    let mut count = 0;
    let status = loop {
        let Some((&width, tail)) = input.split_first() else { break 0 };
        let Some(rest) = tail.get(usize::from(width)..) else { break 1 };
        let Some(slot) = output.get_mut(count) else { break 2 };
        slot.write(n - input.len());
        count += 1;
        input = rest;
    };
    (status, count, n - input.len())
}

#[no_mangle]
pub unsafe extern "C" fn colang_index(
    src: *const u8,
    n: usize,
    offsets: *mut usize,
    capacity: usize,
    written: *mut usize,
    offset: *mut usize,
) -> u32 {
    let input = if n == 0 { &[] } else { from_raw_parts(src, n) };
    let slots = if capacity == 0 { &mut [] } else { from_raw_parts_mut(offsets.cast(), capacity) };
    let (status, count, pos) = index(input, slots);
    written.write(count);
    offset.write(pos);
    status
}
