mod views;
use views::*;
#[no_mangle]
pub unsafe extern "C" fn rust_format_mov_group(remaining:u64,per_frame:u64,frame_bytes:u64,sample_bytes:u64,count:*mut u64,duration:*mut u64,size:*mut u64)->bool{
    if !admit([out(count),out(duration),out(size)]){return false}
    if per_frame>=160{*count=remaining/per_frame;*duration=per_frame;*size=frame_bytes;return true}
    let block=if per_frame<=1{1024}else{(1024/per_frame)*per_frame};let samples=remaining.min(block);
    *count=((remaining.wrapping_add(block-1) as u32) as u64)/block;*duration=samples;
    *size=(if per_frame<=1{samples.wrapping_mul(sample_bytes)}else{(samples/per_frame).wrapping_mul(frame_bytes)}) as u32 as u64;true
}
