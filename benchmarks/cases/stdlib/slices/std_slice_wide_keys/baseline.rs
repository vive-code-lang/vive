#[repr(C)]
#[derive(Clone,Copy)]
pub struct Row { key:u64, serial:u64 }
extern "C" { fn slice_clock_elapsed(reset:u64,out:&mut u64)->bool; fn rotation_meter(active:u64)->bool; }
#[no_mangle]
pub unsafe extern "C" fn vive_wide(input:*const u8,_:usize,output:*mut u8,_:usize,n:usize,
        cut:usize,fail:u64,result:&mut u64)->bool {
    if n==usize::MAX { return unsafe {slice_clock_elapsed(cut as u64,result)}; }
    let keys=unsafe{std::slice::from_raw_parts(input.cast::<u64>(),n)};
    let mut rows:Vec<_>=keys.iter().enumerate().map(|(i,&key)|Row{key,serial:i as u64}).collect();
    unsafe{rotation_meter(1);}
    let ok=if let Some(child)=rows.get_mut(cut..) {
        if child.len()>1 && fail<(n as u64) && fail>=cut as u64 { false }
        else { child.sort_by_cached_key(|row|row.key); true }
    } else {false};
    unsafe{rotation_meter(0);}
    unsafe{std::slice::from_raw_parts_mut(output.cast::<Row>(),n)}.copy_from_slice(&rows);
    *result=u64::from(ok);
    true
}
