#[path="transform.rs"] mod transform;
extern "C" { fn vive_transform_frame(data:*const u64,n:usize,out:*mut u64)->bool; }
#[no_mangle]
pub unsafe extern "C" fn rust_opt_transform(data:*const u64,n:usize,out:*mut u64)->bool {
    vive_transform_frame(data,n,out)
}
