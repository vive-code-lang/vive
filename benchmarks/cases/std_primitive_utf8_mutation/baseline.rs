extern "C" { fn text_meter(active: u64, sample: u64) -> bool; }

#[no_mangle]
pub unsafe extern "C" fn rust_mutation(raw: *const u8, n: usize, dst: *mut u8, room: usize,
                                       capacity: usize, prefix: usize, first: usize, stop: usize,
                                       op: u64, arg: usize, result: &mut u64) -> bool {
    let mut text = String::with_capacity(capacity);
    text.extend(std::iter::repeat_n('A',prefix));
    let Ok(source) = String::from_utf8(std::slice::from_raw_parts(raw,n).to_vec()) else { return false; };
    let Some(part) = source.get(first..stop) else { return false; };
    text_meter(1,0);
    match op {
        0 => text.push_str(part),
        1 => { let Some(c) = char::from_u32(arg as u32) else { return false; }; text.push(c); },
        2 => text.reserve(arg),
        _ => return false,
    }
    *result = (text.len()*33+text.capacity()) as u64;
    text_meter(0,*result);
    let output = std::slice::from_raw_parts_mut(dst,room);
    let Some(target) = output.get_mut(..text.len()) else { return false; };
    target.copy_from_slice(text.as_bytes());
    true
}
