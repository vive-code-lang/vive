mod views;
use views::{admit,read,write};
#[no_mangle]
pub unsafe extern "C" fn rust_format_jfif(src:*const u8,n:usize,header:*const u8,h:usize,
                                         dst:*mut u8,capacity:usize,skip:u64)->bool {
    if !admit([read(src,n),read(header,h),write(dst,capacity)]) || h<440 || capacity<440 { return false; }
    std::ptr::copy_nonoverlapping(header,dst,440);
    if skip>n as u64 || n-skip as usize>capacity-440 { return false; }
    if skip<n as u64 { std::ptr::copy_nonoverlapping(src.add(skip as usize),dst.add(440),n-skip as usize); }
    true
}
