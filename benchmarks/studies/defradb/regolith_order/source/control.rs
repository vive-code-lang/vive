#[unsafe(no_mangle)]
pub unsafe extern "C" fn order(a: *const u8,n:usize,b:*const u8,m:usize)->u64{
    let x=if n==0 {&[]} else {unsafe {core::slice::from_raw_parts(a,n)}};
    let y=if m==0 {&[]} else {unsafe {core::slice::from_raw_parts(b,m)}};
    match x.cmp(y) {core::cmp::Ordering::Less=>0,core::cmp::Ordering::Equal=>1,core::cmp::Ordering::Greater=>2}
}
