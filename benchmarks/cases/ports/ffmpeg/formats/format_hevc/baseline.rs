mod views;
mod packet_plan;
#[no_mangle]
pub unsafe extern "C" fn rust_format_hevc(src:*const u8,n:usize,width:u64,extra:u64,job:u64,status:*mut u64)->bool {
    packet_plan::plan::<false>(src,n,width,extra,job,status)
}
