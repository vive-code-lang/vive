mod views;
fn shared(a: &[u8], b: &[u8]) -> u64 { u64::from(a[0])*257+u64::from(b[0])+(a.len()+b.len()) as u64 }

#[no_mangle]
pub unsafe extern "C" fn rust_aliases(src: *const u8, n: usize, dst: *mut u8, cap: usize, out: *mut u64) -> bool {
    if !views::admit([views::read(src,n),views::write(dst,cap),views::out(out)]) || n < 5 || cap < 4 { return false; }
    let src = views::bytes(src,n); let dst = std::slice::from_raw_parts_mut(dst,cap);
    let (left,right) = dst.split_at_mut(2); left[0] = right[0];
    *out = shared(src,src)+shared(&src[..4],&src[1..5])+u64::from(left[0]);
    true
}
