// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod view;

fn copy<const W: usize>(src: &[u8], table: &[u8], dst: &mut [u8],
                        rows: usize, count: usize, pitch: usize) -> bool {
    let table = table.as_chunks::<W>().0;
    let mut dst = dst.as_chunks_mut::<W>().0;
    for row in 0..rows {
        if count > dst.len() { return false; }
        let keys = &src[row * pitch..][..count];
        let (cells, rest) = dst.split_at_mut(count);
        if let Some(full) = table.first_chunk::<256>() {
            for (cell, &key) in cells.iter_mut().zip(keys) { *cell = full[key as usize]; }
        } else {
            for (cell, &key) in cells.iter_mut().zip(keys) {
                let Some(value) = table.get(key as usize) else { return false; };
                *cell = *value;
            }
        }
        dst = rest;
    }
    true
}

#[no_mangle]
pub unsafe extern "C" fn rust_std_lookup_rows(src: *const u8, n: usize, table: *const u8, bytes: usize,
        width: u64, rows: u64, count: u64, pitch: u64, dst: *mut u8, space: usize) -> bool {
    if !view::valid(src as usize, n) || !view::valid(table as usize, bytes) || !view::valid(dst as usize, space)
        || !view::disjoint(src as usize, n, dst as usize, space)
        || !view::disjoint(table as usize, bytes, dst as usize, space) { return false; }
    if rows == 0 || count == 0 { return true; }
    if count > n as u64 || (rows > 1 && (pitch >> 63 != 0 || pitch > (n as u64 - count) / (rows - 1)))
        || bytes == 0 || space == 0 { return false; }
    let gather = match width {
        1 => copy::<1>, 2 => copy::<2>, 4 => copy::<4>, 8 => copy::<8>, _ => return false,
    };
    gather(std::slice::from_raw_parts(src, n), std::slice::from_raw_parts(table, bytes),
        std::slice::from_raw_parts_mut(dst, space), rows as usize, count as usize, pitch as usize)
}
