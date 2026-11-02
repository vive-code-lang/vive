include!("text.rs");

#[no_mangle]
pub unsafe extern "C" fn vive_text_utf8_indexed(p: *const u8, n: usize, out: *mut u8, extent: usize,
    spare: u64, fill: u64, op: u64, scalar: u64, lo: u64, hi: u64, tag: *mut u64) -> bool {
    if op >= u64::MAX-1 { return vive_text_elapsed(op, tag); }
    let mut dest = string(p, n);
    dest.reserve_exact(spare as usize);
    dest.truncate(fill as usize);
    let ch = char::from_u32(scalar as u32).unwrap();
    mark(1);
    let value = match op {
        5 => { dest.insert(lo as usize, ch); scalar }
        6 => dest.remove(lo as usize) as u64,
        _ => { dest.replace_range(lo as usize..hi as usize, ""); 0 }
    };
    mark(2);
    let frame = std::slice::from_raw_parts_mut(out, extent);
    for (i, word) in [0,dest.len() as u64,dest.capacity() as u64,value].into_iter().enumerate() {
        frame[i*8..i*8+8].copy_from_slice(&word.to_le_bytes());
    }
    frame[32..32+dest.len()].copy_from_slice(dest.as_bytes());
    *tag = 0;
    true
}
