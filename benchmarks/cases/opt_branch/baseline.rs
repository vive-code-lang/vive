mod view;
#[no_mangle]
pub unsafe extern "C" fn rust_opt_branch(l:u64,r:u64,bypass:u64,out:*mut u64)->bool {
    if !view::valid(out as usize,8) {return false}
    *out=l ^ (7 | (((bypass!=0 || l>=r) as u64)<<63));
    true
}
