mod generated;
#[no_mangle]
pub extern "C" fn vive_cyuv_disjoint(left:u64,lwidth:u64,lpitch:u64,right:u64,rwidth:u64,rpitch:u64,rows:u64)->bool {
    generated::evaluate(left,lwidth,lpitch,right,rwidth,rpitch,rows).is_some()
}
