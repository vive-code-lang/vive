#[no_mangle]
#[inline(never)]
pub fn xatu_ascii_edit_region(view:&mut str,mode:u64) {
    if mode==0 {view.make_ascii_lowercase();} else {view.make_ascii_uppercase();}
}

#[no_mangle]
#[inline(never)]
pub fn xatu_ascii_copy_region(view:&str,mode:u64)->String {
    if mode==2 {view.to_ascii_lowercase()} else {view.to_ascii_uppercase()}
}

#[no_mangle]
pub unsafe extern "C" fn vive_ascii_mut_work(p:*const u8,n:usize,mode:u64,out:*mut u64)->bool {
    let Ok(mut text)=String::from_utf8(std::slice::from_raw_parts(p,n).to_vec()) else {return false};
    let value=if mode<2 {xatu_ascii_edit_region(std::hint::black_box(&mut text),mode); text}
              else {xatu_ascii_copy_region(std::hint::black_box(&text),mode)};
    *out=value.bytes().fold(1u64,|h,b|h.wrapping_mul(33).wrapping_add(u64::from(b)));
    true
}
