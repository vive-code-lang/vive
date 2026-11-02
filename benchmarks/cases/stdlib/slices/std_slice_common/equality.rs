extern "C" {
    fn slice_clock_elapsed(reset:u64, result:&mut u64)->bool;
    fn rotation_meter(active:u64)->bool;
}
fn traverse<T: Eq>(data: &[T]) -> u64 {
    let Some(needle)=data.first() else {return 7*33*33};
    let h=data.split(|item| item==needle).fold(7u64,|h,part|h.wrapping_mul(33).wrapping_add(part.len() as u64));
    h.wrapping_mul(33).wrapping_add(data.len() as u64)
}
#[no_mangle]
pub extern "C" fn vive_equality(n:u64, mode:u64, result:&mut u64)->bool {
    if n==u64::MAX { return unsafe{slice_clock_elapsed(mode,result)}; }
    let tags=(0..n).map(|i| (if mode==3 {i%4} else {i})*33+7);
    #[cfg(owner)]
    let data:Vec<Box<[u64]>>=tags.map(|tag|Box::from([tag,tag^90])).collect();
    #[cfg(not(owner))]
    let data:Vec<_>=tags.collect();
    unsafe{rotation_meter(1);}
    *result=traverse(&data);
    unsafe{rotation_meter(0);}
    true
}
