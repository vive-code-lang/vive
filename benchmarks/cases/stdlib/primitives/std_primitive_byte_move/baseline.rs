include!("range_control.rs");
mod views;

#[no_mangle]
pub unsafe extern "C" fn rust_move(data: *mut u8, len: usize, a: u64, b: u64, c: u64, out: *mut u64) -> bool {
    if !views::admit([views::write(data,len),views::out(out)]) { return false; }
    move_body(&View {data,len},&a,&b,&c,&mut *out)
}
