include!("search_control.rs");

#[no_mangle]
pub unsafe extern "C" fn rust_text_search(raw: *const u8, n: usize, pat: *const u8, m: usize,
                                          out: *mut u8, cap: usize, a: usize, b: usize, c: usize,
                                          d: usize, op: usize, sample: &mut u64) -> bool {
    *sample = stock(std::slice::from_raw_parts(raw,n), std::slice::from_raw_parts(pat,m),
                    [a,b,c,d], op, std::slice::from_raw_parts_mut(out,cap), true);
    true
}
