include!("seek_control.rs");

#[no_mangle]
pub unsafe extern "C" fn rust_std_primitive_octets_seek(raw:*const u8,len:usize,start:usize,skip:usize,
    count:usize,target:u64,reverse:u64,result:*mut u64)->bool {
    let owner=std::slice::from_raw_parts(raw,len).to_vec();
    if let Some(index)=seek(&owner,start,skip,count,target,reverse!=0) {
        result.write(index as u64);
        true
    } else { false }
}
