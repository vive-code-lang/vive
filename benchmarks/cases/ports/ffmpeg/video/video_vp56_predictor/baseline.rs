// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
include!("ranges.rs");

unsafe fn bytes<'a>(data: *const u8, length: usize) -> &'a [u8] {
    if length == 0 { &[] } else { std::slice::from_raw_parts(data, length) }
}

fn coordinate(center: u64, offset: u8) -> u64 {
    center.wrapping_add(offset as i8 as u64) as i16 as u64
}

#[no_mangle]
pub unsafe extern "C" fn rust_video_vp56_predictor(
    grid: *const u8, grid_size: usize, offsets: *const u8, offset_size: usize,
    owners: *const u8, owner_size: usize, width: u64, height: u64, row: u64, column: u64,
    reference: u64, stride: u64, type_at: u64, vector_at: u64, owner_stride: u64, prior_rank: u64,
    candidates: *mut u8, capacity: usize, first_rank: *mut u64, context: *mut u64,
) -> bool {
    if !admitted([Span(grid as usize, grid_size, false), Span(offsets as usize, offset_size, false),
                  Span(owners as usize, owner_size, false), Span(candidates as usize, capacity, true),
                  Span(first_rank as usize, 8, true), Span(context as usize, 8, true)]) { return false; }
    let grid = bytes(grid, grid_size);
    let offsets = bytes(offsets, offset_size);
    let owners = bytes(owners, owner_size);
    let (mut first, mut second, mut selected) = (0u32, 0u32, prior_rank);
    for rank in 0..12 {
        let Some(&dx) = offsets.get(2 * rank) else { return false };
        let x = coordinate(column, dx);
        if x >= width { continue; }
        let Some(&dy) = offsets.get(2 * rank + 1) else { return false };
        let y = coordinate(row, dy);
        if y >= height { continue; }
        let block = y.wrapping_mul(width).wrapping_add(x).wrapping_mul(stride);
        let Some(&kind) = grid.get(block.wrapping_add(type_at) as usize) else { return false };
        let Some(&owner) = owners.get((kind as u64).wrapping_mul(owner_stride) as usize) else { return false };
        if owner as u64 != reference { continue; }
        let at = block.wrapping_add(vector_at) as usize;
        let Some(vector) = grid.get(at..).and_then(|tail| tail.get(..4)) else { return false };
        let motion = u32::from_le_bytes([vector[0], vector[1], vector[2], vector[3]]);
        if motion == 0 || motion == first { continue; }
        if first != 0 { second = motion; break; }
        first = motion;
        selected = rank as u64;
    }
    if capacity < 4 { return false; }
    std::ptr::copy_nonoverlapping(first.to_le_bytes().as_ptr(), candidates, 4);
    if capacity < 8 { return false; }
    std::ptr::copy_nonoverlapping(second.to_le_bytes().as_ptr(), candidates.add(4), 4);
    *first_rank = selected;
    *context = if second != 0 { 0 } else if first != 0 { 2 } else { 1 };
    true
}
