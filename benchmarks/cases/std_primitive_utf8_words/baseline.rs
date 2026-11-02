include!("words_control.rs");

#[no_mangle]
pub unsafe extern "C" fn rust_words(raw: *const u8, n: usize, dst: *mut u8, cap: usize,
                                    lo: usize, hi: usize, op: u64, result: &mut u64) -> bool {
    let Ok(text) = String::from_utf8(std::slice::from_raw_parts(raw,n).to_vec()) else { return false; };
    let Some(view) = text.get(lo..hi) else { return false; };
    text_meter(1,0);
    *result = visit(view,op,None);
    text_meter(0,*result);
    visit(view,op,Some(std::slice::from_raw_parts_mut(dst,cap))) == *result
}
