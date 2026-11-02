include!("text.rs");

#[no_mangle]
pub unsafe extern "C" fn vive_text_utf8_range(p: *const u8, n: usize, q: *const u8, m: usize,
    out: *mut u8, extent: usize, spare: u64, lo: u64, hi: u64, from: u64, limit: u64,
    insert: u64, tag: *mut u64) -> bool {
    if insert >= u64::MAX-1 { return vive_text_elapsed(insert, tag); }
    let mut dest = string(p, n);
    dest.reserve_exact(spare as usize);
    let donor = string(q, m);
    let part = &donor[from as usize..limit as usize];
    mark(1);
    if insert != 0 { dest.insert_str(lo as usize, part); }
    else { dest.replace_range(lo as usize..hi as usize, part); }
    mark(2);
    let frame = std::slice::from_raw_parts_mut(out, extent);
    for (i, word) in [0,dest.len(),dest.capacity(),donor.len(),part.len()].into_iter().enumerate() {
        frame[i*8..i*8+8].copy_from_slice(&(word as u64).to_le_bytes());
    }
    let mut at = 40;
    for item in [dest.as_bytes(),donor.as_bytes(),part.as_bytes()] {
        frame[at..at+item.len()].copy_from_slice(item);
        at += item.len();
    }
    *tag = 0;
    true
}
