mod view;
#[no_mangle]
pub unsafe extern "C" fn rust_opt_count(x:u64,hi:*mut u64,lo:*mut u64)->bool {
    if !view::admitted(hi as usize,8,lo) { return false }
    *hi=x.leading_zeros() as u64;
    *lo=x.trailing_zeros() as u64;
    true
}
