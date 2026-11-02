// SPDX-License-Identifier: LGPL-2.1-or-later
#[no_mangle]
pub unsafe extern "C" fn transfer(src: *const u8, src_size: usize, dst: *mut u8, dst_size: usize,
    width: usize, capacity: usize, mut at: usize, used: usize, mut count: usize, writing: usize, end: &mut usize) -> bool {
    if count > if writing != 0 { capacity.wrapping_sub(used) } else { used } { return false; }
    let mut external = 0;
    while count != 0 {
        if at >= capacity { return false; }
        let part = count.min(capacity - at);
        let bytes = part * width;
        let (from, to) = if writing != 0 { (external, at * width) } else { (at * width, external) };
        if from > src_size || bytes > src_size - from || to > dst_size || bytes > dst_size - to { return false; }
        std::ptr::copy_nonoverlapping(src.add(from), dst.add(to), bytes);
        at += part;
        if at == capacity { at = 0; }
        count -= part;
        external += bytes;
    }
    *end = at;
    true
}
