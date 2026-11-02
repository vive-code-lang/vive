mod views;

#[no_mangle]
pub unsafe extern "C" fn rust_prefix(s: *const u8, n: usize, at: usize, p: *const u8, m: usize,
                                     fold: u64, out: *mut u64) -> bool {
    if !views::admit([views::read(s,n),views::read(p,m),views::out(out)]) { return false; }
    let pattern = views::bytes(p,m);
    let candidate = views::bytes(s,n).get(at..).and_then(|tail| tail.get(..m));
    *out = u64::from(m == 0 || candidate.is_some_and(|v| if fold == 0 {v == pattern}
                                                       else {v.eq_ignore_ascii_case(pattern)}));
    true
}
