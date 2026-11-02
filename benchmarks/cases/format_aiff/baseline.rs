mod views;
use views::{admit,out};
#[no_mangle]
pub unsafe extern "C" fn rust_format_aiff(extent:u64,offset:u64,align:u64,bytes:*mut u64,pts:*mut u64,duration:*mut u64)->bool {
    if !admit([out(bytes),out(pts),out(duration)]) || !(1..=4096).contains(&align) ||
        offset>=extent || offset%align!=0 || (extent-offset)%align!=0 { return false; }
    let count=((extent-offset)/align).min(4096/align);
    bytes.write(count*align); pts.write(offset/align); duration.write(count); true
}
