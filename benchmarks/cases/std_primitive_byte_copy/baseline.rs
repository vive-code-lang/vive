include!("copy_control.rs");
mod views;

#[no_mangle]
pub unsafe extern "C" fn rust_copy(p: *const u8, n: usize, q: *mut u8, cap: usize, out: *mut u64) -> bool {
    if !views::admit([views::read(p,n),views::write(q,cap),views::out(out)]) { return false; }
    checked_body(&Source {data:p, len:n}, &Destination {data:q, len:cap}, &mut *out)
}
