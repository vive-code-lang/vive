use std::slice;

#[repr(C)]
pub struct View { data: *mut u8, len: usize }

// The shared emitted C entry has already admitted the byte view and output slot.
#[no_mangle]
pub unsafe extern "C" fn move_body(v: &View, src: &u64, dst: &u64, count: &u64, out: &mut u64) -> bool {
    let (s,d,n) = (*src as usize,*dst as usize,*count as usize);
    if s > v.len || n > v.len-s || d > v.len || n > v.len-d { return false; }
    if n != 0 { unsafe { slice::from_raw_parts_mut(v.data,v.len) }.copy_within(s..s+n,d); }
    *out = *count;
    true
}

#[no_mangle]
pub unsafe extern "C" fn fill_body(v: &View, start: &u64, count: &u64, byte: &u64, out: &mut u64) -> bool {
    let (s,n) = (*start as usize,*count as usize);
    if *byte > 255 || s > v.len || n > v.len-s { return false; }
    if n != 0 { (unsafe { slice::from_raw_parts_mut(v.data,v.len) })[s..s+n].fill(*byte as u8); }
    *out = *count;
    true
}
