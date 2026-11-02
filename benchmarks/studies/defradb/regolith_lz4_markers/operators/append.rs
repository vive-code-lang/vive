
extern crate alloc;
use alloc::vec::Vec;

/// Appends an ordered copy from the initialized prefix into reserved capacity.
pub fn append_match(output: &mut Vec<u8>, start: usize, count: usize) -> Option<()> {
    if count == 0 { return Some(()); }
    let dest = output.len();
    let end = dest.checked_add(count)?;
    if start >= dest || end > output.capacity() { return None; }
    let mut next = 0;
    // The checked copy reads before its write cursor. Each write initializes
    // the next slot, and the positive distance also bounds each bulk-copy seed.
    let ok = unsafe {
        vive_regolith_expand(output.as_mut_ptr(), end, start as u64, (start + count) as u64,
                             dest as u64, &mut next)
    };
    if ok && next == end as u64 {
        // The entire appended prefix has been written, and end is within capacity.
        unsafe { output.set_len(end); }
        Some(())
    } else {
        None
    }
}
