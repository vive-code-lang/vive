include!("word-control.rs");
extern "C" { fn vive_text_elapsed(mode: u64, result: *mut u64) -> bool; }

#[no_mangle]
pub unsafe extern "C" fn vive_text_utf8_whitespace(p: *const u8, n: usize, out: *mut u8, extent: usize,
    lo: usize, hi: usize, op: u64, score: &mut u64) -> bool {
    if op >= u64::MAX-1 { return vive_text_elapsed(op,score); }
    rust_words(p,n,out,extent,lo,hi,op,score)
}
