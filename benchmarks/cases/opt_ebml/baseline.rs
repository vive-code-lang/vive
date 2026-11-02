mod view;
mod cast;
#[no_mangle]
pub unsafe extern "C" fn rust_opt_ebml(x:u64,out:*mut u64)->bool {
    view::valid(out as usize,8) && cast::vive_entry(x,&mut *out)
}
