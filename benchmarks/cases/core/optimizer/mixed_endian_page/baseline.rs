#[repr(C)]
pub struct Input { data: *const u8, size: usize }
#[repr(C)]
pub struct Output { data: *mut u8, size: usize }

fn copy_records(src: &[u8], dst: &mut [u8], tags: &mut [u8], mut i: usize,
                out: &mut usize, marks: &mut usize, limit: usize, cap: u64) -> Option<()> {
    loop {
        let tag = u16::from_le_bytes(*src.get(i..)?.first_chunk()?);
        i += 2;
        *dst.get_mut(*out..)?.first_chunk_mut()? = tag.to_le_bytes();
        *out += 2;
        let value = u32::from_be_bytes(*src.get(i..)?.first_chunk()?);
        i += 4;
        if u64::from(tag) > cap { return None; }
        *dst.get_mut(*out..)?.first_chunk_mut()? = value.to_le_bytes();
        *out += 4;
        *tags.get_mut(*marks)? = tag as u8;
        *marks += 1;
        if *out >= limit { return Some(()); }
    }
}

#[no_mangle]
pub unsafe extern "C" fn page_worker(src: Input, dst: Output, tags: Output, i: usize,
                                     out: &mut usize, marks: &mut usize, limit: usize, cap: u64) -> bool {
    let src = if src.size == 0 { &[] } else { unsafe { std::slice::from_raw_parts(src.data, src.size) } };
    let dst = if dst.size == 0 { &mut [] } else { unsafe { std::slice::from_raw_parts_mut(dst.data, dst.size) } };
    let tags = if tags.size == 0 { &mut [] } else { unsafe { std::slice::from_raw_parts_mut(tags.data, tags.size) } };
    copy_records(src, dst, tags, i, out, marks, limit, cap).is_some()
}
