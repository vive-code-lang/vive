mod views;
use views::*;
#[no_mangle]
pub unsafe extern "C" fn rust_format_caf_fixed(count:u64,align:u64,frames:u64,size:u64,front:u64,tail:u64,packets:*mut u64,bytes:*mut u64,duration:*mut u64)->bool{
    let max=i64::MAX as u64;if !admit([out(packets),out(bytes),out(duration)]) || align==0 || frames==0 || (count==0 && size>max){return false}
    let n=if count!=0{count}else{size/align};let trim=front.wrapping_add(tail);
    if n>max/align || n>max/frames || trim>n*frames{return false} *packets=n;*bytes=n*align;*duration=n*frames-trim;true
}
