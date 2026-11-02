mod views;
use views::{admit, bytes, out, read, write};

fn xiph(wire: &mut std::slice::Iter<u8>) -> Option<usize> {
    let mut size = 0;
    for &byte in wire {
        size += usize::from(byte);
        if byte < 255 { return Some(size); }
    }
    None
}

fn vint(wire: &mut std::slice::Iter<u8>) -> Option<(i64, u32)> {
    let first = *wire.next()?;
    if first == 0 { return None; }
    let width = first.leading_zeros() + 1;
    let mut value = i64::from(first & ((128 >> (width - 1)) - 1));
    for _ in 1..width { value = (value << 8) | i64::from(*wire.next()?); }
    Some((value, width))
}

fn variable_sizes(wire: &mut std::slice::Iter<u8>, mode: u64, sizes: &mut [u32]) -> Option<()> {
    let (last, earlier) = sizes.split_last_mut()?;
    let mut total = 0;
    let mut previous = 0i64;
    for (i, slot) in earlier.iter_mut().enumerate() {
        let size = if mode == 1 {
            xiph(wire)?
        } else {
            let (value, width) = vint(wire)?;
            previous = if i == 0 { value } else { previous + value - ((1 << (7 * width - 1)) - 1) };
            usize::try_from(previous).ok()?
        };
        total += size;
        if total > wire.len() { return None; }
        *slot = size as u32;
    }
    *last = (wire.len() - total) as u32;
    Some(())
}

#[no_mangle]
pub unsafe extern "C" fn rust_mkv_laces(src: *const u8, len: usize, mode: u64,
                                        table: *mut u8, capacity: usize,
                                        offset: *mut u64, frames: *mut u64) -> bool {
    if !admit([read(src,len), write(table,capacity), out(offset), out(frames)])
        || len > i32::MAX as usize || mode > 3 { return false; }
    let mut wire = bytes(src,len).iter();
    let count = if mode == 0 { 1 } else {
        match wire.next() {
            Some(&count) if count > 0 => usize::from(count) + 1,
            _ => return false,
        }
    };
    if capacity < 4 * count { return false; }
    let slots = std::slice::from_raw_parts_mut(table, 4 * count).chunks_exact_mut(4);
    if mode == 0 || mode == 2 {
        if wire.len() % count != 0 { return false; }
        let size = ((wire.len() / count) as u32).to_le_bytes();
        for slot in slots { slot.copy_from_slice(&size); }
    } else {
        let mut sizes = [0u32;256];
        let sizes = &mut sizes[..count];
        if variable_sizes(&mut wire,mode,sizes).is_none() { return false; }
        for (slot, size) in slots.zip(sizes) { slot.copy_from_slice(&size.to_le_bytes()); }
    }
    offset.write((len - wire.len()) as u64);
    frames.write(count as u64);
    true
}
