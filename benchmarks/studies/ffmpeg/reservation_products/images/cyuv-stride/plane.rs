mod generated;
#[no_mangle] pub unsafe extern "C" fn vive_cyuv_plane(extent:u64, first:u64, pitch:u64, width:u64, rows:u64, base:u64, packet:u64, readable:u64, low:*mut u64, step:*mut u64)->bool {
    if let Some((a,p))=generated::evaluate(extent,first,pitch,width,rows,base,packet,readable) {
        unsafe { *low=a; *step=p; } true
    } else { false }
}